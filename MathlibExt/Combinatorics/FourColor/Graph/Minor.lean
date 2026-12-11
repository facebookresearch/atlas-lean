/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Graph minors given by branch sets

A minor model of a simple graph `H` in a simple graph `G` assigns to every vertex of `H` a
nonempty set of vertices of `G` (its branch set), such that distinct branch sets are disjoint,
every branch set is connected inside itself, and adjacent vertices of `H` have adjacent branch
sets. We show that minor models compose, that injective homomorphisms (subgraphs, induced
subgraphs) and contractions of connected fibres give minor models, and that the forbidden-minor
predicates `HasK5Minor` and `HasK33Minor` of the four color theorem say exactly that `K₅`,
respectively `K₃,₃`, is a minor; both are therefore monotone along minors.
-/

@[expose] public section

namespace MetaMathlibExt

namespace FourColor

open SimpleGraph

/-- **Graphs with a $K_5$ minor.** A simple graph $G$ has $K_5$ as a minor if there are five
nonempty, pairwise disjoint sets of vertices $S_1, \dots, S_5$ such that any two vertices in the
same set are joined by a walk in $G$ all of whose vertices lie in that set, and for all distinct
$i, j$ some vertex of $S_i$ is adjacent in $G$ to some vertex of $S_j$.

This mirrors, with an identical body, `MetaMathlibExt.HasK5Minor` of
`WantedExt/Combinatorics/Graph/FourColorTheoremWanted.lean`. -/
def HasK5Minor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ S : Fin 5 → Set V,
    (∀ i, ∃ x, x ∈ S i) ∧
    Pairwise (fun i j => ∀ x, x ∈ S i → x ∈ S j → False) ∧
    (∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ S i) ∧
    ∀ i j, i ≠ j → ∃ u ∈ S i, ∃ v ∈ S j, G.Adj u v

/-- **Graphs with a $K_{3,3}$ minor.** A simple graph $G$ has $K_{3,3}$ as a minor if there are
six nonempty, pairwise disjoint sets of vertices $L_1, L_2, L_3, R_1, R_2, R_3$ such that any two
vertices in the same set are joined by a walk in $G$ all of whose vertices lie in that set, and
for all $i, j \in \{1, 2, 3\}$ some vertex of $L_i$ is adjacent in $G$ to some vertex of $R_j$.

This mirrors, with an identical body, `MetaMathlibExt.HasK33Minor` of
`WantedExt/Combinatorics/Graph/FourColorTheoremWanted.lean`. -/
def HasK33Minor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ L R : Fin 3 → Set V,
    (∀ i, ∃ x, x ∈ L i) ∧
    (∀ j, ∃ x, x ∈ R j) ∧
    (∀ i j, ∀ x, x ∈ L i → x ∈ R j → False) ∧
    Pairwise (fun i i' => ∀ x, x ∈ L i → x ∈ L i' → False) ∧
    Pairwise (fun j j' => ∀ x, x ∈ R j → x ∈ R j' → False) ∧
    (∀ i, ∀ u ∈ L i, ∀ v ∈ L i, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ L i) ∧
    (∀ j, ∀ u ∈ R j, ∀ v ∈ R j, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ R j) ∧
    ∀ i j, ∃ u ∈ L i, ∃ v ∈ R j, G.Adj u v

/-- **Planarity by forbidden minors.** A simple graph $G$ is planar in this sense if it has
neither $K_5$ nor $K_{3,3}$ as a minor.

This mirrors, with an identical body, `MetaMathlibExt.IsPlanar` of
`WantedExt/Combinatorics/Graph/FourColorTheoremWanted.lean`. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasK5Minor G ∧ ¬ HasK33Minor G

variable {U V W : Type*}

/-- **Minor model.** A minor model of a simple graph $H$ on $W$ in a simple graph $G$ on $V$ is a
family of branch sets $B_w \subseteq V$, $w \in W$, such that every $B_w$ is nonempty, $B_a$ and
$B_b$ are disjoint for $a \ne b$, any two vertices of $B_w$ are joined by a walk of $G$ whose
vertices all lie in $B_w$, and whenever $a, b$ are adjacent in $H$ some vertex of $B_a$ is
adjacent in $G$ to some vertex of $B_b$. -/
structure MinorModel (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- The branch set of a vertex of `H`. -/
  branch : W → Set V
  /-- Every branch set is nonempty. -/
  nonempty : ∀ w, (branch w).Nonempty
  /-- Branch sets of distinct vertices are disjoint. -/
  disjoint : Pairwise fun a b => Disjoint (branch a) (branch b)
  /-- Every branch set is connected inside itself. -/
  connected : ∀ w, ∀ u ∈ branch w, ∀ v ∈ branch w,
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ branch w
  /-- Adjacent vertices of `H` have adjacent branch sets. -/
  adj : ∀ a b, H.Adj a b → ∃ u ∈ branch a, ∃ v ∈ branch b, G.Adj u v

/-- **Minor relation.** A simple graph $H$ is a minor of a simple graph $G$ if there is a minor
model of $H$ in $G$. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Nonempty (MinorModel H G)

namespace MinorModel

variable {H : SimpleGraph W} {K : SimpleGraph U} {G : SimpleGraph V}

/-- A walk of `K` lifts, through a minor model of `K` in `G`, to a walk of `G` that stays inside
the branch sets of the vertices the walk visits. -/
theorem exists_walk (M : MinorModel K G) {S : Set U} :
    ∀ {a b : U} (p : K.Walk a b), (∀ c ∈ p.support, c ∈ S) →
      ∀ u ∈ M.branch a, ∀ v ∈ M.branch b,
        ∃ q : G.Walk u v, ∀ x ∈ q.support, ∃ c ∈ S, x ∈ M.branch c
  | _, _, .nil, hS, u, hu, v, hv => by
      obtain ⟨q, hq⟩ := M.connected _ u hu v hv
      exact ⟨q, fun x hx => ⟨_, hS _ (by simp), hq x hx⟩⟩
  | a, _, .cons h p, hS, u, hu, v, hv => by
      obtain ⟨u', hu', v', hv', huv⟩ := M.adj _ _ h
      obtain ⟨q₁, hq₁⟩ := M.connected a u hu u' hu'
      obtain ⟨q₂, hq₂⟩ := exists_walk M p (fun c hc => hS c (by simp [hc])) v' hv' v hv
      refine ⟨q₁.append (.cons huv q₂), fun x hx => ?_⟩
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact ⟨a, hS a (by simp), hq₁ x hx⟩
      · exact ⟨a, hS a (by simp), hu'⟩
      · exact hq₂ x hx

/-- **Composition of minor models.** A minor model of `H` in `K` and a minor model of `K` in `G`
give a minor model of `H` in `G`, whose branch set at `w` is the union of the branch sets of `G`
over the branch set of `w` in `K`. -/
def trans (M₁ : MinorModel H K) (M₂ : MinorModel K G) : MinorModel H G where
  branch w := {x | ∃ c ∈ M₁.branch w, x ∈ M₂.branch c}
  nonempty w := by
    obtain ⟨c, hc⟩ := M₁.nonempty w
    obtain ⟨x, hx⟩ := M₂.nonempty c
    exact ⟨x, c, hc, hx⟩
  disjoint a b hab := by
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨c, hc, hx⟩ ⟨c', hc', hx'⟩
    obtain rfl : c = c' := by
      by_contra hne
      exact Set.disjoint_left.mp (M₂.disjoint hne) hx hx'
    exact Set.disjoint_left.mp (M₁.disjoint hab) hc hc'
  connected w u hu v hv := by
    obtain ⟨c, hc, hu⟩ := hu
    obtain ⟨c', hc', hv⟩ := hv
    obtain ⟨p, hp⟩ := M₁.connected w c hc c' hc'
    exact M₂.exists_walk p hp u hu v hv
  adj a b hab := by
    obtain ⟨c, hc, c', hc', hcc⟩ := M₁.adj a b hab
    obtain ⟨u, hu, v, hv, huv⟩ := M₂.adj c c' hcc
    exact ⟨u, ⟨c, hc, hu⟩, v, ⟨c', hc', hv⟩, huv⟩

/-- **Injective homomorphisms give minor models.** An injective graph homomorphism
$f : H \to G$ gives the minor model with branch sets $B_w = \{f(w)\}$. -/
def ofInjective (f : H →g G) (hf : Function.Injective f) : MinorModel H G where
  branch w := {f w}
  nonempty w := ⟨f w, rfl⟩
  disjoint a b hab := Set.disjoint_singleton.mpr fun h => hab (hf h)
  connected w u hu v hv := by
    rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    exact ⟨Walk.nil, by simp⟩
  adj a b h := ⟨f a, rfl, f b, rfl, f.map_rel h⟩

/-- **Contractions give minor models.** Let $f : V \to W$ be surjective such that any two
vertices with the same image are joined by a walk of $G$ inside their common fibre, and such that
adjacent vertices of $H$ have adjacent preimages. Then the fibres $B_w = f^{-1}(w)$ form a minor
model of $H$ in $G$. -/
def ofSurjective (f : V → W) (hf : Function.Surjective f)
    (hconn : ∀ u v, f u = f v → ∃ p : G.Walk u v, ∀ x ∈ p.support, f x = f u)
    (hadj : ∀ a b, H.Adj a b → ∃ u v, f u = a ∧ f v = b ∧ G.Adj u v) : MinorModel H G where
  branch w := f ⁻¹' {w}
  nonempty w := by
    obtain ⟨v, hv⟩ := hf w
    exact ⟨v, hv⟩
  disjoint a b hab := by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx hx'
    have hx : f x = a := hx
    have hx' : f x = b := hx'
    exact hab (hx.symm.trans hx')
  connected w u hu v hv := by
    have hu : f u = w := hu
    have hv : f v = w := hv
    obtain ⟨p, hp⟩ := hconn u v (hu.trans hv.symm)
    exact ⟨p, fun x hx => ((hp x hx).trans hu : f x = w)⟩
  adj a b h := by
    obtain ⟨u, v, hu, hv, huv⟩ := hadj a b h
    exact ⟨u, hu, v, hv, huv⟩

end MinorModel

namespace IsMinor

variable {H : SimpleGraph W} {K : SimpleGraph U} {G : SimpleGraph V}

/-- **Reflexivity of the minor relation.** Every simple graph is a minor of itself. -/
theorem refl (G : SimpleGraph V) : IsMinor G G :=
  ⟨MinorModel.ofInjective (Hom.id) Function.injective_id⟩

/-- **Transitivity of the minor relation.** If $H$ is a minor of $K$ and $K$ is a minor of $G$,
then $H$ is a minor of $G$. -/
theorem trans (h₁ : IsMinor H K) (h₂ : IsMinor K G) : IsMinor H G :=
  ⟨h₁.some.trans h₂.some⟩

/-- **Injective homomorphisms give minors.** If there is an injective graph homomorphism from
$H$ to $G$, then $H$ is a minor of $G$. -/
theorem of_injective (f : H →g G) (hf : Function.Injective f) : IsMinor H G :=
  ⟨MinorModel.ofInjective f hf⟩

/-- **Subgraphs are minors.** If $G' \le G$ are simple graphs on the same vertex set, then $G'$ is
a minor of $G$. -/
theorem of_le {G' : SimpleGraph V} (h : G' ≤ G) : IsMinor G' G :=
  of_injective ⟨id, fun hab => h hab⟩ Function.injective_id

/-- **Induced subgraphs are minors.** For every set $s$ of vertices, the subgraph of $G$ induced
on $s$ is a minor of $G$. -/
theorem induce (s : Set V) : IsMinor (G.induce s) G :=
  of_injective (Embedding.induce s).toHom Subtype.val_injective

/-- **Isomorphic graphs are minors.** If $H$ is isomorphic to $G$, then $H$ is a minor of $G$. -/
theorem of_iso (e : H ≃g G) : IsMinor H G :=
  of_injective e.toHom e.injective

/-- **Contractions are minors.** If $f : V \to W$ is surjective, its fibres are connected in $G$,
and adjacent vertices of $H$ have adjacent preimages, then $H$ is a minor of $G$. -/
theorem of_surjective (f : V → W) (hf : Function.Surjective f)
    (hconn : ∀ u v, f u = f v → ∃ p : G.Walk u v, ∀ x ∈ p.support, f x = f u)
    (hadj : ∀ a b, H.Adj a b → ∃ u v, f u = a ∧ f v = b ∧ G.Adj u v) : IsMinor H G :=
  ⟨MinorModel.ofSurjective f hf hconn hadj⟩

end IsMinor

/-- **$K_5$ minors are minor models of the complete graph.** A simple graph $G$ satisfies
`HasK5Minor` if and only if the complete graph on five vertices is a minor of $G$. -/
theorem hasK5Minor_iff {V : Type} (G : SimpleGraph V) :
    HasK5Minor G ↔ IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  constructor
  · rintro ⟨S, h₁, h₂, h₃, h₄⟩
    exact ⟨{ branch := S
             nonempty := h₁
             disjoint := fun i j hij => Set.disjoint_left.mpr fun x hx hx' => h₂ hij x hx hx'
             connected := h₃
             adj := fun i j hij => h₄ i j hij }⟩
  · rintro ⟨M⟩
    exact ⟨M.branch, M.nonempty,
      fun i j hij x hx hx' => Set.disjoint_left.mp (M.disjoint hij) hx hx',
      M.connected, fun i j hij => M.adj i j hij⟩

/-- **$K_{3,3}$ minors are minor models of the complete bipartite graph.** A simple graph $G$
satisfies `HasK33Minor` if and only if the complete bipartite graph $K_{3,3}$ is a minor of
$G$. -/
theorem hasK33Minor_iff {V : Type} (G : SimpleGraph V) :
    HasK33Minor G ↔ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  constructor
  · rintro ⟨L, R, hL, hR, hLR, hLL, hRR, cL, cR, hadj⟩
    refine ⟨{ branch := Sum.elim L R
              nonempty := ?_
              disjoint := ?_
              connected := ?_
              adj := ?_ }⟩
    · rintro (i | j)
      exacts [hL i, hR j]
    · rintro (i | j) (i' | j') hne <;> rw [Set.disjoint_left]
      · exact fun x hx hx' => hLL (fun h => hne (congrArg Sum.inl h)) x hx hx'
      · exact fun x hx hx' => hLR i j' x hx hx'
      · exact fun x hx hx' => hLR i' j x hx' hx
      · exact fun x hx hx' => hRR (fun h => hne (congrArg Sum.inr h)) x hx hx'
    · rintro (i | j)
      exacts [cL i, cR j]
    · rintro (i | j) (i' | j') h
      · simp at h
      · exact hadj i j'
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj i' j
        exact ⟨v, hv, u, hu, huv.symm⟩
      · simp at h
  · rintro ⟨M⟩
    refine ⟨fun i => M.branch (.inl i), fun j => M.branch (.inr j), fun i => M.nonempty _,
      fun j => M.nonempty _, ?_, ?_, ?_, fun i => M.connected _, fun j => M.connected _, ?_⟩
    · intro i j x hx hx'
      exact Set.disjoint_left.mp (M.disjoint (by simp)) hx hx'
    · intro i i' hii x hx hx'
      exact Set.disjoint_left.mp (M.disjoint (by simpa using hii)) hx hx'
    · intro j j' hjj x hx hx'
      exact Set.disjoint_left.mp (M.disjoint (by simpa using hjj)) hx hx'
    · intro i j
      exact M.adj _ _ (by simp)

/-- **$K_5$ minors pass up along minors.** If $H$ is a minor of $G$ and $H$ has a $K_5$ minor,
then $G$ has a $K_5$ minor. -/
theorem HasK5Minor.of_isMinor {V W : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (hm : IsMinor H G) (h : HasK5Minor H) : HasK5Minor G :=
  (hasK5Minor_iff G).mpr (((hasK5Minor_iff H).mp h).trans hm)

/-- **$K_{3,3}$ minors pass up along minors.** If $H$ is a minor of $G$ and $H$ has a $K_{3,3}$
minor, then $G$ has a $K_{3,3}$ minor. -/
theorem HasK33Minor.of_isMinor {V W : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (hm : IsMinor H G) (h : HasK33Minor H) : HasK33Minor G :=
  (hasK33Minor_iff G).mpr (((hasK33Minor_iff H).mp h).trans hm)

/-- **Planarity passes down along minors.** If $H$ is a minor of $G$ and $G$ has neither a $K_5$
nor a $K_{3,3}$ minor, then neither has $H$. -/
theorem IsPlanar.of_isMinor {V W : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (hm : IsMinor H G) (h : IsPlanar G) : IsPlanar H :=
  ⟨fun h5 => h.1 (h5.of_isMinor hm), fun h33 => h.2 (h33.of_isMinor hm)⟩

end FourColor

end MetaMathlibExt
