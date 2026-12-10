# Principal *-polarizations of abelian surfaces with an action of a maximal quaternion order

Let $\Delta$ be an indefinite quaternion division algebra over $\mathbb{Q}$, $\delta$ the product of
the primes at which $\Delta$ ramifies, $\mathcal{O}_\Delta$ a maximal order of $\Delta$ stable under
the canonical involution $x \mapsto \bar x$, and $t \in \mathcal{O}_\Delta$ with $t^2 = -\delta$; let
$x^* = t^{-1} \bar x t$, a positive involution of $\Delta$ that stabilizes $\mathcal{O}_\Delta$. Let
$W$ be $\mathcal{O}_\Delta$ as a left $\mathcal{O}_\Delta$-module and $U \subset
\Delta^*(\mathbb{A}_f)$ a compact open subgroup. For $U = U(N)$, the group of units of
$\mathcal{O}_\Delta \otimes \widehat{\mathbb{Z}}$ congruent to $1$ modulo an integer $N$, a level-$U$
structure on an abelian scheme $A$ with an action of $\mathcal{O}_\Delta$ is an
$\mathcal{O}_\Delta$-linear isomorphism $\nu \colon A_N \simeq W \otimes \mathbb{Z}/N\mathbb{Z}$; for
general $U$, with $U(N) \subset U$, it is a class $\bar\nu$ modulo $U$ of such isomorphisms, given
locally for the étale topology.

For a scheme $S$ and a triple $(A, \iota, \bar\nu)$ with $A$ an abelian scheme over $S$ of relative
dimension $2$, $\iota \colon \mathcal{O}_\Delta \to \operatorname{End}_S A$ an action of
$\mathcal{O}_\Delta$ and $\bar\nu$ a level-$U$ structure, a *-polarization is a polarization $\lambda$
of $A$ such that at every geometric point $s$ of $S$ the Rosati involution of $\lambda$ on
$\operatorname{End}^0(A_s)$ induces $*$ on $\mathcal{O}_\Delta$ through $\iota$.

If $S$ has characteristic $0$, then every such triple has a principal *-polarization, and it is
unique. In particular this holds for $S = \operatorname{Spec} \mathbb{C}$ and $U = U(3)$: every
complex abelian surface with an action of $\mathcal{O}_\Delta$ and a full level-3 structure has a
unique principal *-polarization.

## Expansion

This node is still to be broken down. The statement is Boutot and Carayol's Proposition (1.5); its
printed proof is an outline, and a good expansion states and links, each from a source that proves
it:

- the existence, on $A$ over $\operatorname{Spec} \mathbb{C}$ with its action $\iota$, of a
  *-polarization, unique up to a rational number (Boutot and Carayol cite [Mi], J. S.
  Milne, *Points of Shimura varieties mod. p*, Proc. Symp. Pure Math. 33, Part 2, Amer. Math. Soc.,
  1979, 165–184, Lemma 1.1, and [Bo], J.-F. Boutot, *Variétés de Shimura : le problème de modules
  en inégale caractéristique*, exposé III, 43–62, in L. Breen and J.-P. Labesse, *Variétés de
  Shimura et fonctions L*, Publ. Math. Univ. Paris VII 6, 1979, §8);
- Lemme (1.6) and Sous-lemme (1.7), the local statements on $W_\ell$ through which Boutot and
  Carayol prove the proposition, with the facts they call well known ("il est bien connu") proved;
- the reduction from a base $S$ of characteristic $0$ to $S = \operatorname{Spec} \mathbb{C}$, which
  Boutot and Carayol state in one sentence.

## Depends on

- [Polarization](../polarization.md), for polarizations of abelian schemes and principal ones
- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian schemes of relative dimension 2
- [The ramified primes of the quaternion algebra $H_{a,b}$](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/quaternion-algebra-ramified-primes.md),
  for the primes at which a quaternion algebra over $\mathbb{Q}$ ramifies

## Proof depends on

- [Polarization](../polarization.md), for the polarizations whose Rosati involutions the proof
  compares

## Sources

- J.-F. Boutot and H. Carayol, *Uniformisation p-adique des courbes de Shimura : les théorèmes de
  Čerednik et de Drinfeld*, Astérisque 196–197 (1991), from p. 45, read in the scan of the volume on
  Numdam (file `AST_1991__196-197__1_0.pdf`): Ch. III, 0.1, p. 125 ("un corps de quaternions Δ,
  indéfini, de centre Q"; "U ⊂ Δ*(A_f) un sous-groupe compact ouvert"); 0.2, p. 126 (δ); 0.5,
  p. 127 (the maximal order O_Δ "stable par l'involution canonique"; "x* = t⁻¹x̄t"; "LEMME. — On
  peut choisir t tel que : t ∈ O_Δ ; t² = −δ."; "noter que cette dernière stabilise l'ordre O_Δ";
  W, "l'ordre O_Δ, vu avec sa structure de O_Δ-module à gauche"); Théorème (1.1) and 1.2 (a)–(b),
  p. 128 (the triples (A, ι, ν̄) with "A est un schéma abélien sur S de dimension relative 2";
  "U = U(N) est le sous-groupe des unités de (O_Δ ⊗ Ẑ) qui sont congrues à 1 modulo un entier N,
  une structure de niveau U (ou N) est la donnée d'un isomorphisme O_Δ-linéaire :
  ν : A_N ≃ W ⊗ (Z/NZ)"; "localement pour la topologie étale, d'une classe ν̄ modulo U");
  1.5 and Proposition (1.5), p. 129 ("une *-polarisation est une polarisation λ de A telle que, en
  chaque point géométrique s de S, l'involution de Rosati correspondante sur End⁰(A_s) induise sur
  O_Δ (via ι) l'involution *"; "PROPOSITION (1.5). — Soit S un schéma de caractéristique 0 et
  (A, ι, ν̄) ∈ M_U(S). Alors il existe sur A une *-polarisation principale. Une telle polarisation
  est unique."); its proof, pp. 129–130 ("On se ramène aussitôt au cas où S = Spec(C)"; "on avait
  montré l'existence d'une *-polarisation, et son unicité à un nombre rationnel près"), through
  Lemme (1.6) and Sous-lemme (1.7) ("Cela résulte clairement du lemme suivant"; "Ce sous-lemme se
  vérifie immédiatement").
