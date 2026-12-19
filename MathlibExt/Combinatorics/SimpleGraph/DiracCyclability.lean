/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.Fans
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Perm.Subperm

/-!
# Dirac's prescribed-vertex cyclability theorem

In a finite `k`-vertex-connected graph, `k ≥ 2`, any set of at most `k` marked
vertices belongs to one simple cycle. No cyclic order is prescribed, and extra
unmarked vertices are allowed. The proof inserts a new mark using two disjoint
legs of a fan truncated at their first contact with the old cycle. If the cycle is
shorter than the connectivity, take a smaller fan reaching every cycle vertex. This
case also works when *all* those vertices are protected. On a longer cycle, index
each attachment by the number of protected vertices seen from the marked root. Two
attachments receiving the same index enclose no protected vertex in their open gap.
-/
namespace SimpleGraph.DiracCyclability
open Finset List Function
open MathlibExt.Combinatorics.Graph.Fans
variable {V : Type*} {G : SimpleGraph V}

/-- **A rooted cyclic listing without a repeated endpoint.** The labels are
distinct and closing the list at its head traces adjacent edges, with length at
least three. This is a certificate for a simple cycle, not just a closed walk.

Source: Balachandran and Hebbar, [*Cyclability, Connectivity and Circumference*, §1 and Lemma 4, pp. 1, 3](https://arxiv.org/pdf/2211.03095v2#page=3); explicit listing used here. -/
@[expose] public def CycleList (G : SimpleGraph V) (a : V) (l : List V) :=
    l.head? = some a ∧ l.Nodup ∧ 3 ≤ l.length ∧ (l ++ [a]).IsChain G.Adj

/-- **Cyclability of a marked set.** A single actual graph cycle contains all
the marks. Its support need not equal the prescribed set.

Source: Balachandran–Hebbar, [§1, p. 1](https://arxiv.org/pdf/2211.03095v2#page=1). -/
@[expose] public def Cyclable (G : SimpleGraph V) (S : Finset V) := ∃ a, ∃ c :
    G.Walk a a, c.IsCycle ∧ ∀ v ∈ S, v ∈ c.support
private lemma headshape {l : List V} {a : V} (h : l.head? = some a) : ∃ t, l = a :: t := by
  cases l with
  | nil => simp at h
  | cons b t => obtain rfl := Option.some.inj h; exact ⟨t, rfl⟩
private lemma cycle_list {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    ∃ l, CycleList G a l ∧ l ++ [a] = c.support := by
  let l := c.support.dropLast
  have eq : l ++ [a] = c.support := by simp [l]
  have len := congrArg List.length eq
  simp only [length_append, length_cons, length_nil, Nat.zero_add, Walk.length_support] at len
  have big : 3 ≤ l.length := by have := hc.three_le_length; omega
  have hd := congrArg List.head? eq; have root : c.support.head?=some a := by
    rw [List.head?_eq_some_head c.support_ne_nil, c.head_support]
  refine ⟨l, ⟨?_, hc.nodup_dropLast_support, big, eq ▸ c.isChain_adj_support⟩, eq⟩
  rw [root, List.head?_append] at hd; cases he : l.head? with
  | none => have e : l = [] := List.head?_eq_none_iff.mp he; simp [e] at big
  | some x => simpa [he] using hd

/-- **Decode a listing into a Mathlib cycle with the same vertices.** The only
extra entry in the walk support is its repeated initial vertex at the end.

Source: Balachandran–Hebbar, [§1 and Lemma 4, pp. 1, 3](https://arxiv.org/pdf/2211.03095v2#page=3); certificate conversion derived here. -/
public theorem ring_cycle {a : V} {l : List V} (r : CycleList G a l) : ∃ c :
    G.Walk a a, c.IsCycle ∧ c.support = l ++ [a] := by
  obtain ⟨t, rfl⟩ := headshape r.1
  let L := (a :: t) ++ [a]; have non : L ≠ [] := List.cons_ne_nil _ _
  let w := Walk.ofSupport L non r.2.2.2
  have hd : L.head non = a := rfl
  have last : L.getLast non = a := by simp [L]
  let c : G.Walk a a := w.copy hd last
  have eq : c.support = L := by simp only [c, w, Walk.support_copy, Walk.support_ofSupport]
  have len : c.length = (a :: t).length := by
    have z := congrArg List.length eq; simp [L] at z; simp; omega
  refine ⟨c, ?_, eq⟩; rw [Walk.isCycle_iff_isPath_tail_and_le_length, len]; refine ⟨?_, r.2.2.1⟩
  have live : ¬c.Nil := by rw [Walk.not_nil_iff_lt_length, len]; simp
  rw [Walk.isPath_def, c.support_tail_of_not_nil live, eq]; change (t ++ [a]).Nodup
  exact (List.perm_append_comm (l₁ := t) (l₂ := [a])).nodup_iff.mpr r.2.1

section Gap
variable [DecidableEq V]
private def tag (S : Finset V) (b : V) : List V → ℕ
  | [] => 0
  | x :: xs => (if x ∈ S then 1 else 0) + (if x = b then 0 else tag S b xs)
private lemma front {b : V} (S : Finset V) (p q : List V) (out : b ∉ p) : tag S b
    (p ++ b :: q) = p.countP (fun x => decide (x ∈ S)) + (if b ∈ S then 1 else 0) := by
  induction p with
  | nil => simp [tag]
  | cons x p ih =>
    simp only [List.mem_cons, not_or] at out
    simp [tag, Ne.symm out.1, ih out.2, List.countP_cons, Nat.add_comm, Nat.add_left_comm]
private lemma tag_bound (S : Finset V) (b : V) (l : List V) (nd : l.Nodup) : tag S b l ≤ S.card :=
    by
  have upper (q : List V) : tag S b q ≤ q.countP (fun x => decide (x ∈ S)) := by
    induction q with
    | nil => rfl
    | cons x t ih => by_cases m : x ∈ S <;> by_cases eq : x =
      b <;> simp [tag, List.countP_cons, m, eq] <;> omega
  apply (upper l).trans
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
  exact card_le_card (fun x xm => by simpa using (List.mem_filter.mp (List.mem_toFinset.mp xm)).2)
private def Gap (S T : Finset V) (l : List V) := ∃ (p : List V) (u : V) (m : List V) (v : V) (q :
    List V), l = p ++ u :: (m ++ v :: q) ∧ u ∈ T ∧ v ∈ T ∧ ∀ z ∈ m, z ∉ S
private lemma gap_of_equal {S T : Finset V} {l : List V} {u v : V} (nd : l.Nodup) (ut : u ∈ T)
    (vt : v ∈ T) (eq : tag S u l = tag S v l) {p m q : List V} (decomp : l =
      p ++ u :: (m ++ v :: q)) : Gap S T l := by
  subst l
  have first := List.nodup_append'.mp nd
  have uno : u ∉ p := fun h => first.2.2 h List.mem_cons_self
  have second := (List.nodup_cons.mp first.2.1).2
  have vno : v ∉ p ++ u :: m := by
    intro h; rcases List.mem_append.mp h with vp | vm
    · exact first.2.2 vp (by simp)
    · rcases List.mem_cons.mp vm with vu | vm
      · exact (List.nodup_cons.mp first.2.1).1 (by simp [← vu])
      · exact (List.nodup_append'.mp second).2.2 vm List.mem_cons_self
  have split : p ++ u :: (m ++ v :: q) = (p ++ u :: m) ++ v :: q := by simp [List.append_assoc]
  rw [front S _ _ uno] at eq
  rw [split, front S _ _ vno, List.countP_append, List.countP_cons] at eq
  refine ⟨p, u, m, v, q, rfl, ut, vt, ?_⟩; intro z zm zs
  have pos : 0 < m.countP (fun x => decide (x ∈ S)) := by
    rw [List.countP_eq_length_filter, List.length_pos_iff]
    intro nil
    have mm : z ∈ m.filter (fun x => decide (x ∈ S)) := List.mem_filter.mpr ⟨zm, decide_eq_true zs⟩
    simp [nil] at mm
  by_cases us : u ∈ S <;> by_cases vs : v ∈ S <;> simp only [us, vs, decide_true, decide_false,
    ite_true, ite_false, Bool.false_eq_true] at eq <;> omega
private lemma somewhere {S T : Finset V} {l : List V} (nd : l.Nodup) {u v : V} (um : u ∈ l) (vm :
    v ∈ l) (ut : u ∈ T) (vt : v ∈ T) (ne : u ≠ v) (eq : tag S u l = tag S v l) : Gap S T l := by
  obtain ⟨p, q, id⟩ := List.append_of_mem um; subst l
  rcases List.mem_append.mp vm with vp | vq
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem vp
    apply gap_of_equal nd vt ut eq.symm (p := a) (m := b) (q := q); simp
  · have vq' := (List.mem_cons.mp vq).resolve_left ne.symm
    obtain ⟨a, b, rfl⟩ := List.append_of_mem vq'; exact gap_of_equal nd ut vt eq rfl
omit [DecidableEq V] in
private lemma pigeon_gap {a : V} {S T : Finset V} {l : List V} (nd : l.Nodup) (hd :
    l.head? = some a) (root : a ∈ S) (tin : ∀ v ∈ T, v ∈ l) (lt : S.card < T.card) :
    Gap S T l := by
  classical
  -- The first vertex is marked, so prefix counts start at one rather than zero.
  let f (v : V) := tag S v l - 1
  have into : ∀ v ∈ T, f v ∈ Finset.range S.card := by
    intro v _; have b := tag_bound S v l nd; have pos : 0 < tag S v l := by
      obtain ⟨q, e⟩ := headshape hd; rw [e, tag]; simp [root]
    exact Finset.mem_range.mpr (by change tag S v l - 1 < S.card; omega)
  obtain ⟨u, ut, v, vt, ne, id⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using
    lt : (Finset.range S.card).card < T.card) into
  apply somewhere nd (tin u ut) (tin v vt) ut vt ne
  obtain ⟨q, rfl⟩ := headshape hd
  change tag S u _ - 1 = tag S v _ - 1 at id; simpa [tag, root] using id
end Gap


/-- **Fan stopped at first contacts with a target.** Its distinct attachment
vertices lie in the target. Each leg runs from the same source through its ordered
interior to its attachment; all interior vertices are outside the target and
interiors of different legs are disjoint. Arbitrary fans need not already satisfy
this first-contact property.

Source: Balachandran–Hebbar, [proof of Lemma 4, p. 3](https://arxiv.org/pdf/2211.03095v2#page=3); explicit first-contact invariant used for splicing. -/
public structure Contacts (G : SimpleGraph V) (x : V) (B : Finset V) (m : ℕ) where
  /-- First vertex of the fan leg in the target. -/
  hit : Fin m → V
  /-- Interior of each truncated leg in traversal order. -/
  inside : Fin m → List V
  /-- Each attachment belongs to the target. -/
  mem : ∀ i, hit i ∈ B
  /-- Different legs attach at different labels. -/
  inj : Injective hit
  /-- Each truncated leg follows graph edges. -/
  chain : ∀ i, (x :: (inside i ++ [hit i])).IsChain G.Adj
  /-- The labels on a truncated leg are distinct. -/
  simple : ∀ i, (x :: (inside i ++ [hit i])).Nodup
  /-- No interior label has yet reached the target. -/
  avoids : ∀ i y, y ∈ inside i → y ∉ B
  /-- Interiors of distinct legs are disjoint. -/
  disjoint : ∀ i j, i ≠ j → List.Disjoint (inside i) (inside j)
private lemma hit_first (B : Finset V) (l : List V) (someHit : ∃ y ∈ l, y ∈ B) :
    ∃ mid y rest, l = mid ++ y :: rest ∧ y ∈ B ∧ ∀ v ∈ mid, v ∉ B := by
  classical
  induction l with
  | nil => simp at someHit
  | cons v t ih =>
    by_cases h : v ∈ B; · exact ⟨[], v, t, rfl, h, by simp⟩
    obtain ⟨y, ym, yb⟩ := someHit
    obtain ⟨mid, z, rest, eq, zb, avoid⟩ := ih ⟨y, (List.mem_cons.mp ym).resolve_left (fun e => h
      (e ▸ yb)), yb⟩
    exact ⟨v :: mid, z, rest, by simp [eq], zb, fun u um => (List.mem_cons.mp um).elim
      (fun e => e ▸ h) (avoid u)⟩

/-- **Truncating a Menger fan preserves its size.** Stop each leg when it first
visits the target. Attachments are still distinct: a common first hit would be a
common vertex different from the source in two original legs.

Source: Balachandran–Hebbar, [Lemma 4, p. 3](https://arxiv.org/pdf/2211.03095v2#page=3), fan to the cycle. -/
public theorem truncate {x : V} {B : Finset V} {m : ℕ} (out : x ∉ B) (F : Fan G x (B :
    Set V) m) : ∃ C : Contacts G x B m, ∀ i, (x :: (C.inside i ++ [C.hit i])).IsPrefix
      (F.path i).val.support := by
  classical
  let s (i : Fin m) := (F.path i).val.support
  have decomp (i : Fin m) : ∃ mid y rest, s i = x :: (mid ++ y :: rest) ∧ y ∈ B ∧
    ∀ v ∈ mid, v ∉ B := by
    have hd : (s i).head?=some x := by
      rw [List.head?_eq_some_head (F.path i).val.support_ne_nil]
      exact congrArg some (F.path i).val.head_support
    obtain ⟨l, sl⟩ := headshape hd
    have en := (F.path i).val.end_mem_support; change F.endpoint i ∈ s i at en; rw [sl] at en
    obtain ⟨mid, y, rest, e, ym, avoid⟩ := hit_first B l ⟨F.endpoint i,
      (List.mem_cons.mp en).resolve_left (fun eq => out (eq ▸ F.endpoint_mem i)), F.endpoint_mem i⟩
    exact ⟨mid, y, rest, by rw [sl, e], ym, avoid⟩
  choose mid hit rest eq mem avoid using decomp
  let leg (i : Fin m) := x :: (mid i ++ [hit i])
  have pref (i : Fin m) : leg i ++ rest i = s i := by
    simp [leg, eq, List.append_assoc]
  have sub (i : Fin m) {v : V} (vm : v ∈ leg i) : v ∈ s i := pref i ▸ List.mem_append_left _ vm
  have nd (i : Fin m) : (leg i).Nodup := by
    have n := (F.path i).property.support_nodup
    change (s i).Nodup at n; rw [← pref] at n; exact n.of_append_left
  refine ⟨⟨hit, mid, mem, ?_, ?_, nd, avoid, ?_⟩, fun i => ⟨rest i, (pref i)⟩⟩
  · intro i j h; by_contra ne
    have mi : hit i ∈ leg i := by simp [leg]
    have mj : hit i ∈ leg j := by simp [leg, h]
    have bad := F.disjoint i j ne _ (sub i mi) (sub j mj); exact out (bad ▸ mem i)
  · intro i
    have h := (F.path i).val.isChain_adj_support
    change (s i).IsChain G.Adj at h; rw [← pref] at h; exact h.left_of_append
  · intro i j ne v im jm
    have e := F.disjoint i j ne v (sub i (by simp [leg, im])) (sub j (by simp [leg, jm]))
    exact (nd i).notMem (by simp [← e, im])

private lemma link {R : V → V → Prop} {p q : List V} {u : V} (a : (p ++ [u]).IsChain R) (b :
    (u :: q).IsChain R) : (p ++ u :: q).IsChain R := by
  simpa only [List.append_assoc, List.singleton_append] using a.append_overlap (l₃ := q) b (by simp)
/-- **Interior list for a pair of fan legs.** Traverse the first leg’s interior backwards,
pass through the source, and follow the second interior forwards. For distinct legs
from outside the target, this gives the interior of a simple detour. The function
forms the list even when the two leg indices coincide; it does not check distinctness.

Source: Balachandran–Hebbar, [proof of Lemma 4, p. 3](https://arxiv.org/pdf/2211.03095v2#page=3); explicit local construction. -/
@[expose] public def interior {x : V} {B : Finset V} {m : ℕ} (F : Contacts G x B m) (i j :
    Fin m) := (F.inside i).reverse ++ x :: F.inside j
private lemma detour {x : V} {B : Finset V} {m : ℕ} (F : Contacts G x B m) {i j : Fin m} (ne :
    i ≠ j) :
    let b := interior F i j
    x ∈ b ∧ b.Nodup ∧ (∀ v ∈ b, v = x ∨ v ∉ B) ∧ (F.hit i :: (b ++ [F.hit j])).IsChain G.Adj := by
  let I := F.inside i; let J := F.inside j
  have ni := F.simple i; have nj := F.simple j
  have si : I.Nodup := (List.nodup_cons.mp ni).2.of_append_left
  have sj : J.Nodup := (List.nodup_cons.mp nj).2.of_append_left
  have xi : x ∉ I := fun e => ni.notMem (List.mem_append_left _ e)
  have xj : x ∉ J := fun e => nj.notMem (List.mem_append_left _ e)
  refine ⟨by simp [interior], List.nodup_append'.mpr ⟨by simpa using
    si, List.nodup_cons.mpr ⟨xj, sj⟩, ?_⟩, ?_, ?_⟩
  · intro v vm vj; have vi : v ∈ I :=
      List.mem_reverse.mp vm; rcases List.mem_cons.mp vj with rfl | y; · exact xi vi
    exact F.disjoint i j ne vi y
  · intro v vm; rcases List.mem_append.mp vm with u | u
    · exact Or.inr (F.avoids i v (List.mem_reverse.mp u))
    · exact (List.mem_cons.mp u).imp_right (F.avoids j v)
  · have rev := List.isChain_reverse.mpr ((F.chain i).imp fun _ _ h => h.symm)
    have l : ((F.hit i :: I.reverse) ++ [x]).IsChain G.Adj := by
      simpa [I, List.reverse_cons, List.reverse_append] using rev
    simpa [interior, I, List.append_assoc] using link l (F.chain j)
private lemma replace_chain {R : V → V → Prop} {u v : V} {p m q b : List V} (old : (p ++ u ::
    (m ++ v :: q)).IsChain R) (bridge : (u :: (b ++ [v])).IsChain R) : (p ++ u ::
      (b ++ v :: q)).IsChain R := by
  have right : (v :: q).IsChain R := (show ((p ++ u :: m) ++ v :: q).IsChain R
    by simpa [List.append_assoc] using old).right_of_append
  have left : (p ++ [u]).IsChain R := (show ((p ++ [u]) ++ (m ++ v :: q)).IsChain R by simpa using
    old).left_of_append
  exact link left (link (p := u :: b) bridge right)
private lemma insert_fresh {A B I : List V} (old : (A ++ B).Nodup) (nd : I.Nodup) (fresh :
    ∀ z ∈ I, z ∉ A ++ B) : (A ++ (I ++ B)).Nodup := by
  obtain ⟨a, b, ab⟩ := List.nodup_append'.mp old; apply List.nodup_append'.mpr
  refine ⟨a, List.nodup_append'.mpr ⟨nd, b, fun z im bm => fresh z im
    (List.mem_append_right _ bm)⟩, ?_⟩
  intro z am m
  exact (List.mem_append.mp m).elim (fun im => fresh z im (List.mem_append_left _ am)) (ab am)
private lemma replace_ring {a u v : V} {p m q b : List V} (r : CycleList G a (p ++ u ::
    (m ++ v :: q))) (nd : b.Nodup) (fresh : ∀ z ∈ b, z ∉ p ++ u :: (m ++ v :: q)) (live : b ≠ [])
      (bridge : (u :: (b ++ [v])).IsChain G.Adj) : CycleList G a (p ++ u :: (b ++ v :: q)) := by
  let A := p ++ [u]; let B := v :: q
  have small : (A ++ B).Sublist (p ++ u :: (m ++ v :: q)) := by simp [A, B]
  have ok := insert_fresh (r.2.1.sublist small) nd (fun z zm e => fresh z zm (small.subset e))
  refine ⟨?_, by simpa [A, B] using ok, ?_, ?_⟩
  · cases p with | nil => exact r.1 | cons w t => exact r.1
  · have pos := List.length_pos_iff.mpr live; simp; omega
  · have orig : (p ++ u :: (m ++ v :: (q ++ [a]))).IsChain G.Adj := by
      simpa [List.append_assoc] using r.2.2.2
    simpa [List.append_assoc] using replace_chain orig bridge


section Insertion
variable [DecidableEq V]

/-- **Replace a mark-free cycle segment by two fan legs.** The endpoint labels
come from a first-contact fan. The replacement keeps the root and every protected
label and adds the source. Marks may occur at either attachment; only the open
interior of the discarded segment must avoid them.

Source: Balachandran–Hebbar, [proof of Lemma 4, p. 3](https://arxiv.org/pdf/2211.03095v2#page=3); labeled splicing statement derived here. -/
public theorem splice {a x : V} {p mid q : List V} {u v : V} {S : Finset V} {m : ℕ} (r :
    CycleList G a (p ++ u :: (mid ++ v :: q))) (outside : x ∉ p ++ u :: (mid ++ v :: q))
    (keep : ∀ z ∈ S, z ∈ p ++ u :: (mid ++ v :: q)) (gap : ∀ z ∈ mid, z ∉ S)
    (F : Contacts G x (p ++ u :: (mid ++ v :: q)).toFinset m) {i j : Fin m} (ui : F.hit i =
      u) (vj : F.hit j = v) :
    let L := p ++ u :: (interior F i j ++ v :: q); CycleList G a L ∧ ∀ z ∈ insert x S, z ∈ L := by
  have d := (List.nodup_append'.mp r.2.1).2.1
  have uv : u ≠ v := fun e => d.notMem (by simp [e])
  have ne : i ≠ j := fun eq => uv (ui.symm.trans ((congrArg F.hit eq).trans vj))
  let b := interior F i j; obtain ⟨xb, nd, avoids, chain⟩ := detour F ne; rw [ui, vj] at chain
  have fresh {z : V} (zm : z ∈ b) : z ∉ p ++ u :: (mid ++ v :: q) := by
    rcases avoids z zm with rfl | no
    · exact outside
    · exact mt List.mem_toFinset.mpr no
  refine ⟨replace_ring r nd (fun _ zm => fresh zm) (fun h => by simp [h] at xb) chain, ?_⟩
  intro z zm; rcases Finset.mem_insert.mp zm with rfl | zs
  · simp [xb]
  · have old := keep z zs
    have no : z ∉ mid := fun m => gap z m zs
    simp only [List.mem_append, List.mem_cons] at old ⊢; tauto

/-- **Inserting one missing prescribed vertex into a rooted cycle.** In a finite
`k`-connected graph, suppose fewer than `k` vertices of the old cycle are protected,
including its root. A prescribed vertex outside the cycle can be added without losing
the protected set. Take `k` fan legs if the cycle is long enough; otherwise attach one
leg to every cycle vertex and replace a single edge. Unprotected vertices may be lost.

Source: Balachandran–Hebbar, [Lemma 4 and proof, p. 3](https://arxiv.org/pdf/2211.03095v2#page=3); the shorter-cycle case and first-contact truncation are explicit here. -/
public theorem insert_mark [Fintype V] {k : ℕ} (conn : G.IsVertexConnected k) {a x : V} {l :
    List V} {S : Finset V} (r : CycleList G a l) (root : a ∈ S) (keep : ∀ z ∈ S, z ∈ l)
      (budget : S.card < k) (out : x ∉ l) :
    ∃ L, CycleList G a L ∧ ∀ z ∈ insert x S, z ∈ L := by
  let B := l.toFinset; let m := min k B.card
  have le : m ≤ k := min_le_left ..
  have smaller : G.IsVertexConnected m := ⟨le.trans_lt conn.card_gt, fun T h => conn.2 T
    (h.trans_le le)⟩
  obtain ⟨fan⟩ := exists_fan_of_isVertexConnected smaller x B (mt List.mem_toFinset.mp out)
    (min_le_right ..)
  -- Truncation is necessary: a path to a cycle vertex can meet the cycle earlier.
  obtain ⟨F, _⟩ := truncate (mt List.mem_toFinset.mp out) fan
  let T := (univ : Finset (Fin m)).image F.hit
  have size : T.card = m := by simp [T, card_image_of_injective _ F.inj]
  have sub : T ⊆ B := by intro u um; obtain ⟨i, _, rfl⟩ := mem_image.mp um; exact F.mem i
  have gap : Gap S T l := by
    by_cases short : B.card ≤ k
    · have eq : T = B := eq_of_subset_of_card_le sub (by rw [size]; exact le_min short le_rfl)
      obtain ⟨t, eqL⟩ := headshape r.1; have len := r.2.2.1; rw [eqL] at len
      cases t with
      | nil => simp at len
      | cons b q => exact ⟨[], a, [], b, q, eqL, by simp [eq, B, eqL], by simp [eq, B, eqL],
        by simp⟩
    · apply pigeon_gap r.2.1 r.1 root (fun _ t => List.mem_toFinset.mp (sub t))
      rw [size]; exact lt_min budget (budget.trans (lt_of_not_ge short))
  obtain ⟨p, u, mid, v, q, eq, um, vm, clear⟩ := gap
  obtain ⟨i, _, hi⟩ := mem_image.mp um; obtain ⟨j, _, hj⟩ := mem_image.mp vm
  subst l; exact ⟨_, splice r out keep clear F hi hj⟩
end Insertion

/-- **Rooted Dirac cyclability.** For `k ≥ 2`, any nonempty set of at most `k`
vertices in a finite `k`-vertex-connected graph is contained in a simple cycle
rooted at any one of those vertices. An arbitrary additional unmarked root counts
against the same budget: it cannot in general be added when all `k` marks are used.
The order of the marks on the cycle is not specified.

Source: G. A. Dirac, *In abstrakten Graphen vorhandene vollständige 4-Graphen und ihre Unterteilungen* (not read; unverified); Balachandran–Hebbar, [Lemma 4, p. 3](https://arxiv.org/pdf/2211.03095v2#page=3). -/
public theorem rooted [Fintype V] {k : ℕ} (hk : 2 ≤ k) (conn : G.IsVertexConnected k) (a : V)
    {S : Finset V} (am : a ∈ S) (size : S.card ≤ k) : ∃ c : G.Walk a a, c.IsCycle ∧
      ∀ v ∈ S, v ∈ c.support := by
  classical
  have two : G.IsVertexConnected 2 := ⟨hk.trans_lt conn.card_gt, fun T h => conn.2 T
    (h.trans_le hk)⟩
  have make (T : Finset V) (at' : a ∈ T) (cap : T.card ≤ k) : ∃ l, CycleList G a l ∧
    ∀ z ∈ T, z ∈ l := by
    induction T using Finset.strongInduction with
    | _ T ih =>
      by_cases only : T = {a}
      · obtain ⟨c, hc⟩ := two.exists_cycle_through a; obtain ⟨l, r, _⟩ := cycle_list hc
        refine ⟨l, r, ?_⟩
        intro z zm
        subst T; obtain rfl := Finset.mem_singleton.mp zm; exact List.mem_of_mem_head? (r.1 ▸ rfl)
      · have non : ¬T ⊆ {a} := fun inc => only (Subset.antisymm inc (singleton_subset_iff.mpr at'))
        obtain ⟨z, zm, zout⟩ := Finset.not_subset.mp non
        have za : z ≠ a := mt Finset.mem_singleton.mpr zout
        have small := erase_ssubset zm; have lt := card_lt_card small
        obtain ⟨l, r, keep⟩ := ih (T.erase z) small (mem_erase.mpr ⟨za.symm, at'⟩) (lt.le.trans cap)
        by_cases member : z ∈ l
        · refine ⟨l, r, ?_⟩; intro v vm; by_cases eq : v = z
          · exact eq ▸ member
          · exact keep v (Finset.mem_erase.mpr ⟨eq, vm⟩)
        · have h := insert_mark conn r (mem_erase.mpr ⟨za.symm, at'⟩) keep (lt.trans_le cap) member
          simpa only [insert_erase zm] using h
  obtain ⟨l, r, mem⟩ := make S am size
  obtain ⟨c, hc, eq⟩ := ring_cycle r
  exact ⟨c, hc, fun v vm => eq ▸ List.mem_append_left _ (mem v vm)⟩

/-- **Dirac's prescribed-vertex cycle theorem.** Every set of at most `k`
vertices in a finite `k`-vertex-connected graph, for `k ≥ 2`, is cyclable, including
the empty prescribed set. The cycle may use additional vertices.

Source: G. A. Dirac (not read; unverified); Balachandran–Hebbar, [§1, p. 1 and Lemma 4, p. 3](https://arxiv.org/pdf/2211.03095v2#page=3). -/
public theorem dirac [Fintype V] {k : ℕ} (hk : 2 ≤ k) (conn : G.IsVertexConnected k) (S :
    Finset V) (size : S.card ≤ k) : Cyclable G S := by
  classical
  by_cases non : S.Nonempty
  · obtain ⟨a, am⟩ := non; exact ⟨a, rooted hk conn a am size⟩
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp non
    have pos : 0 < Fintype.card V := (Nat.zero_le _).trans_lt conn.card_gt
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
    obtain ⟨c, hc, _⟩ := rooted hk conn a (mem_singleton_self a) (by simp; omega)
    exact ⟨a, c, hc, by simp⟩


/-- **Listing certificates are complete for marked cycles.** The required
vertices are checked by inclusion in the listing; a cycle is free to contain other
vertices. Rotations and reversals can give more than one certificate.

Source: Balachandran–Hebbar, [§1, p. 1](https://arxiv.org/pdf/2211.03095v2#page=1), distinction between cyclability and a prescribed cyclic order. -/
public theorem cyclable_iff_ring (G : SimpleGraph V) (S : Finset V) :
    Cyclable G S ↔ ∃ a l, CycleList G a l ∧ ∀ z ∈ S, z ∈ l := by
  constructor
  · rintro ⟨a, c, h, marks⟩; obtain ⟨l, r, eq⟩ := cycle_list h; refine ⟨a, l, r, ?_⟩; intro z zm
    have old := marks z zm; rw [← eq] at old; rcases List.mem_append.mp old with m | m
    · exact m
    · obtain rfl := List.mem_singleton.mp m; exact List.mem_of_mem_head? (r.1 ▸ rfl)
  · rintro ⟨a, l, r, keep⟩
    obtain ⟨c, cyc, eq⟩ := ring_cycle r
    exact ⟨a, c, cyc, fun z zm => eq ▸ List.mem_append_left _ (keep z zm)⟩
private lemma shifts (p : V → Bool) (flips : ∀ x y, G.Adj x y → p x = !p y) (l : List V) (chain :
    l.IsChain G.Adj) : l.dropLast.countP p = l.tail.countP (fun v => !p v) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      have eq := flips a b (List.isChain_cons_cons.mp chain).1; have rec' := ih chain.tail
      change (a :: (b :: t).dropLast).countP p = (b :: t).countP (fun v => !p v)
      simp only [List.countP_cons, eq]; rw [rec']; rfl

/-- **Bipartite obstruction for prescribed vertices.** A single simple cycle
uses equally many vertices of the two shores. Hence no cyclable set can prescribe
more vertices on one shore than exist on the opposite shore, even if the cycle is
allowed additional unmarked vertices.

Source: Balachandran–Hebbar, [§1, p. 1 and complete bipartite examples, p. 6](https://arxiv.org/pdf/2211.03095v2#page=6); the counting obstruction is derived here. -/
public theorem shore_bound [Fintype V] (p : V → Bool) (flips : ∀ x y, G.Adj x y → p x = !p y) {S :
    Finset V} (ok : Cyclable G S) : (S.filter (fun x => p x)).card ≤
      (univ.filter (fun x => !p x)).card := by
  classical
  obtain ⟨a, l, r, mem⟩ := (cyclable_iff_ring G S).mp ok
  obtain ⟨t, rfl⟩ := headshape r.1; let l := a :: t
  have eq := shifts p flips (l ++ [a]) r.2.2.2
  have perm : (t ++ [a]).Perm (a :: t) := List.perm_append_comm (l₂ := [a])
  have count : l.countP p = l.countP (fun v => !p v) := by
    change (l ++ [a]).dropLast.countP p = (t ++ [a]).countP (fun v => !p v) at eq
    rw [List.dropLast_concat] at eq; exact eq.trans (perm.countP_congr (fun _ _ => rfl))
  have calcCard (q : V → Bool) : (l.toFinset.filter fun x => q x).card = l.countP q := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (r.2.1.filter q),
      List.toFinset_filter]
  calc
    _ ≤ (l.toFinset.filter fun v => p v).card := Finset.card_le_card
      (Finset.filter_subset_filter _ (fun v m => List.mem_toFinset.mpr (mem v m)))
    _ = _ := (calcCard p).trans (count.trans (calcCard (fun v => !p v)).symm)
    _ ≤ _ := Finset.card_le_card (filter_subset_filter _ (subset_univ _))

/-- **Sharpness of Dirac's bound.** The complete bipartite graph `K_{k,k+1}`
is `k`-vertex-connected for `k ≥ 2`, but its `k+1` vertices on the larger shore
are not cyclable. Thus even allowing extra vertices cannot raise the universal
prescribed-set guarantee by one.

Source: Balachandran–Hebbar, [Lemma 4, p. 3 and complete bipartite examples, p. 6](https://arxiv.org/pdf/2211.03095v2#page=6); the extremal family and sharpness argument are verified here. -/
public theorem sharp (k : ℕ) (hk : 2 ≤ k) : let H := completeBipartiteGraph (Fin k) (Fin (k + 1))
let S := (univ : Finset (Fin (k + 1))).image (Sum.inr (α := Fin k));
    H.IsVertexConnected k ∧ S.card = k + 1 ∧ ¬Cyclable H S := by
  classical
  let H := completeBipartiteGraph (Fin k) (Fin (k + 1))
  let A := (univ : Finset (Fin k)).image (Sum.inl (β := Fin (k + 1)))
  let B := (univ : Finset (Fin (k + 1))).image (Sum.inr (α := Fin k))
  have aa : A.card = k := by simp [A, card_image_of_injective _ Sum.inl_injective]
  have bb : B.card = k + 1 := by simp [B, card_image_of_injective _ Sum.inr_injective]
  refine ⟨⟨?_, ?_⟩, bb, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · intro U small
    have al : ¬A ⊆ U := fun sub => (card_le_card sub).not_gt (small.trans_eq aa.symm)
    have bl : ¬B ⊆ U := fun sub => (card_le_card sub).not_gt (by omega)
    obtain ⟨a, am, au⟩ := Finset.not_subset.mp al; obtain ⟨b, bm, bu⟩ := Finset.not_subset.mp bl
    obtain ⟨i, _, rfl⟩ := mem_image.mp am; obtain ⟨j, _, rfl⟩ := mem_image.mp bm
    let W := (U : Set (Fin k ⊕ Fin (k + 1)))ᶜ
    let a : W := ⟨Sum.inl i, au⟩; let b : W := ⟨Sum.inr j, bu⟩
    have ab : (H.induce W).Adj a b := Or.inl ⟨rfl, rfl⟩
    apply (H.induce W).connected_iff_exists_forall_reachable.mpr ⟨a, ?_⟩
    rintro ⟨v, vm⟩; cases v with
    | inr y => exact (show (H.induce W).Adj a ⟨Sum.inr y, vm⟩ from Or.inl ⟨rfl, rfl⟩).reachable
    | inl x => exact ab.reachable.trans (show (H.induce W).Adj b ⟨Sum.inl x, vm⟩ from
      Or.inr ⟨rfl, rfl⟩).reachable
  · intro yes; let p : Fin k ⊕ Fin (k + 1) → Bool := Sum.elim (fun _ => false) (fun _ => true)
    have flip (x y) (e : H.Adj x y) : p x = !p y := by
      cases x <;> cases y <;> simp_all [H, completeBipartiteGraph_adj, p]
    have bound := shore_bound p flip yes
    have all : B.filter (fun x => p x) = B := by
      apply filter_true_of_mem; intro x xm; obtain ⟨j, _, rfl⟩ := mem_image.mp xm; rfl
    have other : univ.filter (fun x => !p x) = A := by ext x; cases x <;> simp [p, A]
    change (B.filter (fun x => p x)).card ≤ _ at bound; rw [all, other, aa, bb] at bound; omega

/-- **Check a rooted cycle listing against prescribed labels.** The checker
verifies closure, distinctness, minimum length, every consecutive graph edge and
inclusion of all marks. Additional vertices in the listing are deliberately allowed.

Source: Balachandran–Hebbar, [§1, p. 1](https://arxiv.org/pdf/2211.03095v2#page=1); finite certificate derived here. -/
@[expose] public def check [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S :
    Finset V) (l : List V) : Bool :=
  match l with | [] => false | a :: t => decide ((a :: t).Nodup ∧ 3 ≤ (a :: t).length ∧
    ((a :: t) ++ [a]).IsChain G.Adj ∧ ∀ z ∈ S, z ∈ a :: t)

/-- **Exactness of the certificate check.** Accepted lists are precisely rooted
simple cycles in listing form containing the entire prescribed set.

Source: Balachandran–Hebbar, [§1, p. 1](https://arxiv.org/pdf/2211.03095v2#page=1); finite checker specification derived here. -/
public theorem check_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S :
    Finset V) (l : List V) : check G S l = true ↔ ∃ a, CycleList G a l ∧ ∀ z ∈ S, z ∈ l := by
  cases l with
  | nil => simp [check, CycleList]
  | cons a l => simp [check, CycleList, and_assoc]

/-- **Bounded inventory words.** Enumerate lists of length at most the supplied
budget, taking each entry from the inventory. The cycle checker then removes
repetitions and bad edge steps. A repeated inventory label can duplicate outputs.

Source: Balachandran–Hebbar, [§1, pp. 1–2](https://arxiv.org/pdf/2211.03095v2#page=1), terminal cyclability; finite search space derived here. -/
@[expose] public def words (labels : List V) : ℕ → List (List V)
  | 0 => [[]]
  | k + 1 => [] :: labels.flatMap (fun x => (words labels k).map (List.cons x))
private lemma word_mem (labels : List V) (k : ℕ) (l : List V) :
    l ∈ words labels k ↔ l.length ≤ k ∧ l ⊆ labels := by
  induction k generalizing l with
  | zero => cases l <;> simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      simp only [words, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_map,
        List.length_cons, Nat.add_le_add_iff_right, List.cons_subset]
      constructor
      · rintro ⟨x, xm, t, tm, eq⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq; have rec' := (ih _).mp tm; exact ⟨rec'.1, xm, rec'.2⟩
      · rintro ⟨len, xm, sub⟩; exact ⟨a, xm, l, (ih _).mpr ⟨len, sub⟩, rfl⟩

/-- **Exhaustive labeled certificates from a finite vertex inventory.** Try
bounded inventory words and keep the successful listings. This reference search
claims no polynomial running time and does not quotient rotations or reversals.

Source: Balachandran–Hebbar, [§1, pp. 1–2](https://arxiv.org/pdf/2211.03095v2#page=1), terminal cyclability; exhaustive search derived here. -/
@[expose] public def listings [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (labels :
    List V) (S : Finset V) := (words labels labels.length).filter (check G S)

/-- **Recognition with a complete finite vertex inventory.** The listing family
is nonempty exactly when a Mathlib cycle contains all marks. A negative answer is
about all cycles, not failure of a particular root, fan, or ordering.

Source: Balachandran–Hebbar, [§1, pp. 1–2](https://arxiv.org/pdf/2211.03095v2#page=1); executable decision derived here. -/
public theorem listings_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (labels :
    List V) (covers : ∀ v, v ∈ labels) (S : Finset V) : listings G labels S ≠ [] ↔ Cyclable G S :=
      by
  rw [cyclable_iff_ring]; constructor
  · intro ne
    obtain ⟨l, lm⟩ := List.exists_mem_of_ne_nil _ ne
    have yes := (List.mem_filter.mp lm).2
    obtain ⟨a, r, marks⟩ := (check_iff G S l).mp yes; exact ⟨a, l, r, marks⟩
  · rintro ⟨a, l, r, mem⟩ eq; have sub : l ⊆ labels := fun _ _ => covers _
    have lm : l ∈ listings G labels S := List.mem_filter.mpr ⟨(word_mem labels _ l).mpr
      ⟨(r.2.1.subperm sub).length_le, sub⟩, (check_iff ..).mpr ⟨a, r, mem⟩⟩
    simp [eq] at lm

end SimpleGraph.DiracCyclability
