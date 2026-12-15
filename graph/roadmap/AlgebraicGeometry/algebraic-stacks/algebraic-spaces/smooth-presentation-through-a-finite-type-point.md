# Smooth presentation through a finite-type point

Let $S$ be a locally Noetherian scheme, and let $F : (\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{opp}} \to \mathrm{Set}$ be a functor on the big [fppf](../../grothendieck-topologies/fppf-topology-on-schemes.md) site whose [diagonal](representable-diagonal-equivalences-for-sheaves.md) is representable by [algebraic spaces](algebraic-space-fppf-sheaf-definition.md). Let $k$ be a finite-type field over $S$, let $x_0 \in F(\operatorname{Spec}(k))$, and let $s \in S$ be the image of $\operatorname{Spec}(k) \to S$. Assume that $\mathcal{O}_{S,s}$ is a G-ring and that $F$ satisfies the following five conditions:

1. $F$ is limit preserving: for every directed inverse system of affine $S$-schemes with limit $T = \varprojlim_i T_i$, the canonical map $\varinjlim_i F(T_i) \to F(T)$ is bijective.
2. $F$ satisfies the Rim–Schlessinger condition: for every pushout $Y \amalg_X X'$ in which $Y$, $X$, and $X'$ are spectra of Artinian local rings of finite type over $S$, the map $F(Y \amalg_X X') \to F(Y) \times_{F(X)} F(X')$ is bijective.
3. For every finite-type field $K$ over $S$ and every $a \in F(\operatorname{Spec}(K))$, the tangent space $TF_{K,a}$ is finite dimensional over $K$.
4. Every formal object is effective. A formal object $\xi = (R,\xi_n)$ consists of a Noetherian complete local $S$-algebra $R$, with maximal ideal $\mathfrak m$ and residue field of finite type over $S$, and elements $\xi_n \in F(\operatorname{Spec}(R/\mathfrak m^n))$ for $n \ge 1$ satisfying $\xi_{n+1}|_{\operatorname{Spec}(R/\mathfrak m^n)} = \xi_n$. Effectiveness means that there exists $z \in F(\operatorname{Spec}(R))$ with $\xi_n = z|_{\operatorname{Spec}(R/\mathfrak m^n)}$ for all $n \ge 1$.
5. $F$ satisfies openness of versality: if $W$ is locally of finite type over $S$, $z \in F(W)$, and $w_0 \in W$ is a finite-type point at which $z$ is versal, then there exists an open neighbourhood $w_0 \in W' \subset W$ at every finite-type point of which $z$ is versal. Here $z$ is versal at $w_0$ when the formal object given by $\mathcal{O}_{W,w_0}^{\wedge}$ and the restrictions of $z$ to $\operatorname{Spec}(\mathcal{O}_{W,w_0}/\mathfrak m_{w_0}^n)$ is versal.

**Lemma.** There exist an affine scheme $U$ of finite type over $S$, an element $x \in F(U)$ inducing a smooth morphism $x : U \to F$, and a finite-type point $u_0 \in U$ whose residue field is $k$, such that $x|_{\operatorname{Spec}(k)} = x_0$.

## Expansion

- Define a locally Noetherian scheme (Properties, Definition 01OV).
- Define finite-type points of a scheme (Morphisms, Definition 02J1) and fields of finite type over $S$ (Artin's Axioms, Section 07T2).
- Define G-rings (More on Algebra, Definition 07GH).
- Define the tangent space $TF_{K,a}$ of the functor (Artin's Axioms, Section 07XZ, with Formal Deformation Theory, Definition 06IG).
- Define versality of a formal object, and of $z$ at a finite-type point (Formal Deformation Theory, Definition 06HR, and Artin's Axioms, Section 07XZ).
- Define smoothness of a transformation from a scheme to a functor that is representable by algebraic spaces (Algebraic Stacks, Definition 03YK, with Morphisms of Spaces, Definition 03ZC).
- Prove the formal deformation conditions (S1) and (S2) using Tag 07WU and Remark Tag 07WV.
- Prove the existence of a versal formal object in the sense of Definition Tag 06HR using Tag 06IW.
- Prove the finite-type algebraization with the prescribed residue field and versality at the prescribed point (Tag 07XH).
- Prove that versality at every finite-type point implies condition Tag 07XS (Tag 07XT).
- Prove smoothness from condition Tag 07XS (Tag 07XX).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Artin's Axioms, Lemma ([Tag 07XY](https://stacks.math.columbia.edu/tag/07XY)), Section ([Tag 07XZ](https://stacks.math.columbia.edu/tag/07XZ)), and the functor application in the proof of Proposition 98.17.1 ([Tag 07Y1](https://stacks.math.columbia.edu/tag/07Y1)).
