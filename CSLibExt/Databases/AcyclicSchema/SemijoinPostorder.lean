/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.AcyclicSchema

/-!
# Execution of child-to-parent semijoins

A block of commands targeting one node tests its rows against the children in the block.
Executing the blocks in postorder computes any family of extents satisfying the node recurrence.
-/

public section

namespace Cslib.Databases.AcyclicSchema

variable {N A : Type*} [DecidableEq N] [Fintype A] [DecidableEq A]
variable {sch : N → Finset A}

/-- **What remains after the semijoins at a node.**
A row in the initial left extent survives exactly when it has a compatible right row for
every child. The left extent conforms to the parent scheme. A child may occur repeatedly,
but cannot be the parent itself.

Source: Arenas et al., [Chapter 19, Proposition 19.2, p. 161](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=169),
for bottom-up semijoin evaluation. The fold statement is proved here. -/
theorem mem_runSemijoins_children_iff (s : N) (cs : List N) (hs : s ∉ cs)
    (rights : N → Finset (Tuple A ℕ)) (rows : Finset (Tuple A ℕ)) (hrows : IsOver (sch s) rows)
    (t : Tuple A ℕ) :
    t ∈ runSemijoins sch (cs.map (fun c => (s, c))) (Function.update rights s rows) s ↔
      t ∈ rows ∧ ∀ c ∈ cs, ∃ u ∈ rights c, t.Compatible u := by
  induction cs generalizing rows with
  | nil => simp [runSemijoins]
  | cons c cs ih =>
    obtain ⟨hsc, htail⟩ := List.ne_and_not_mem_of_not_mem_cons hs
    change t ∈ runSemijoins sch _ (semijoinStep sch (Function.update rights s rows) (s, c)) s ↔ _
    simp only [semijoinStep, Function.update_self, Function.update_of_ne hsc.symm,
      Function.update_idem]
    have hnext : IsOver (sch s) (project (sch s) (join rows (rights c))) :=
      fun v hv => hrows v ((mem_project_join_iff hrows).mp hv).1
    rw [ih htail _ hnext, mem_project_join_iff hrows]
    simp only [List.forall_mem_cons, and_assoc]

private theorem runSemijoins_children_congr (s : N) (cs : List N)
    (I J : N → Finset (Tuple A ℕ)) (hs : I s = J s) (hc : ∀ c ∈ cs, I c = J c) :
    runSemijoins sch (cs.map (fun c => (s, c))) I =
      Function.update I s (runSemijoins sch (cs.map (fun c => (s, c))) J s) := by
  induction cs generalizing I J with
  | nil => simp [runSemijoins, ← hs]
  | cons c cs ih =>
    change runSemijoins sch _ (semijoinStep sch I (s, c)) =
      Function.update I s (runSemijoins sch _ (semijoinStep sch J (s, c)) s)
    have hstep : semijoinStep sch I (s, c) s = semijoinStep sch J (s, c) s := by
      simp [semijoinStep, hs, hc c (.head _)]
    have hrest (v : N) (hv : v ∈ cs) :
        semijoinStep sch I (s, c) v = semijoinStep sch J (s, c) v := by
      obtain rfl | hne := eq_or_ne v s
      · exact hstep
      · simpa only [semijoinStep, Function.update_of_ne hne] using hc v (.tail _ hv)
    exact (ih _ _ hstep hrest).trans (Function.update_idem ..)

/-- **Executing a postorder realizes the node recurrence.**
A complete duplicate-free node order that places every child before its parent computes the
given subtree extents if each one satisfies the local semijoin recurrence.

Source: Arenas et al., [Chapter 19, Algorithm 6, p. 162](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=170),
for bottom-up semijoin evaluation. The fold statement is proved here. -/
theorem runSemijoins_postorder_eq (children : N → List N) (postorder : List N)
    (rows subtree : N → Finset (Tuple A ℕ))
    (hrec : ∀ s, subtree s = runSemijoins sch ((children s).map (fun c => (s, c)))
      (Function.update subtree s (rows s)) s)
    (hnd : postorder.Nodup) (hall : ∀ s, s ∈ postorder)
    (horder : ∀ s c, c ∈ children s → postorder.idxOf c < postorder.idxOf s) :
    runSemijoins sch (postorder.flatMap (fun s => (children s).map (fun c => (s, c)))) rows =
      subtree := by
  suffices exec : ∀ (todo : List N) (I : N → Finset (Tuple A ℕ)), todo.Nodup →
      (∀ s ∈ todo, I s = rows s) → (∀ s ∉ todo, I s = subtree s) →
      (∀ s ∈ todo, ∀ c ∈ children s, c ∈ todo → todo.idxOf c < todo.idxOf s) →
      runSemijoins sch (todo.flatMap (fun s => (children s).map (fun c => (s, c)))) I = subtree by
    exact exec postorder rows hnd (fun _ _ => rfl) (fun s hs => (hs (hall s)).elim)
      (fun s _ c hc _ => horder s c hc)
  intro todo
  induction todo with
  | nil =>
    intro I _ _ hdone _
    exact funext fun s => hdone s (by simp)
  | cons s todo ih =>
    intro I hnd hlocal hdone hlt
    have hchild (c : N) (hc : c ∈ children s) : c ∉ s :: todo := fun hmem => by
      simpa using hlt s (.head _) c hc hmem
    have hblock : runSemijoins sch ((children s).map (fun c => (s, c))) I =
        Function.update I s (subtree s) := by
      rw [hrec s]
      apply runSemijoins_children_congr
      · simpa using hlocal s (.head _)
      · intro c hc
        have hne := List.ne_of_not_mem_cons (hchild c hc)
        simpa only [Function.update_of_ne hne] using hdone c (hchild c hc)
    simp only [List.flatMap_cons, runSemijoins, List.foldl_append]
    change runSemijoins sch _ (runSemijoins sch _ I) = _
    rw [hblock]
    apply ih _ hnd.of_cons
    · intro v hv
      have hne : v ≠ s := fun e => hnd.notMem (e ▸ hv)
      simpa only [Function.update_of_ne hne] using hlocal v (.tail _ hv)
    · intro v hv
      obtain rfl | hne := eq_or_ne v s
      · simp
      · simpa only [Function.update_of_ne hne] using
          hdone v (List.not_mem_cons_of_ne_of_not_mem hne hv)
    · intro v hv c hc hct
      have hsv : s ≠ v := fun e => hnd.notMem (e ▸ hv)
      have hsc : s ≠ c := fun e => hnd.notMem (e ▸ hct)
      simpa [List.idxOf_cons, hsv, hsc] using hlt v (.tail _ hv) c hc (.tail _ hct)

/-- **A full postorder runs the recurrence without duplicating commands.** A duplicate-free
order of the same length as the finite node set covers it. If each child block contains no
duplicates and all dependencies precede the target, the concatenation contains no repeated
ordered pair and computes the given subtree extents.

Source: Arenas et al., [Chapter 19, Algorithm 6, p. 162](https://raw.githubusercontent.com/pdm-book/community/main/pdm-public.pdf#page=170),
for processing each node once after its children. The command-list certificate is derived here. -/
theorem postorder_plan_certificate [Fintype N] (children : N → List N) (postorder : List N)
    (rows subtree : N → Finset (Tuple A ℕ))
    (hrec : ∀ s, subtree s = runSemijoins sch ((children s).map (fun c => (s, c)))
      (Function.update subtree s (rows s)) s)
    (hnd : postorder.Nodup) (size : postorder.length = Fintype.card N)
    (hchildren : ∀ s, (children s).Nodup)
    (horder : ∀ s c, c ∈ children s → postorder.idxOf c < postorder.idxOf s) :
    let program := postorder.flatMap fun s => (children s).map (fun c => (s, c))
    program.Nodup ∧ runSemijoins sch program rows = subtree := by
  have full : postorder.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hnd).trans size)
  refine ⟨List.nodup_flatMap.mpr ⟨fun s _ => (hchildren s).map (fun _ _ h => congrArg Prod.snd h),
    hnd.pairwise_of_forall_ne ?_⟩, runSemijoins_postorder_eq children postorder rows subtree
      hrec hnd (fun s => List.mem_toFinset.mp (full ▸ Finset.mem_univ s)) horder⟩
  intro s _ t _ ne
  apply List.disjoint_left.mpr
  rintro xy hx hy
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨d, _, eq⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst eq).symm

end Cslib.Databases.AcyclicSchema
