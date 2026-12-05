# Derivations on a free graded-commutative algebra

Let φ:ΛV→A be a graded-algebra map into a graded-commutative rational algebra. Every linear θ:V→A of degree1 extends uniquely to a φ-derivation D:ΛV→A of degree1, satisfying D(ab)=D(a)φ(b)+(-1)^{|a|}φ(a)D(b). The self-valued case φ=id gives ordinary derivations of ΛV.

The same derivation extension is valid for nonnegative free generators, including degree-zero polynomial variables. The monomial Leibniz formula still respects every graded-commutative relation; there is no odd-square relation for a degree-zero variable.

## Proof sketch

Let $\varepsilon$ be a graded-central square-zero symbol of degree $-1$. In $A\oplus\varepsilon A$, send a homogeneous generator $v$ to $\varphi(v)+\varepsilon\theta(v)$. The assignment preserves degree, including degree zero, and therefore extends uniquely by the free mapping property. The projection to $A$ is $\varphi$. Writing the other component as $\varepsilon D$ and comparing products gives $D(ab)=D(a)\varphi(b)+(-1)^{|a|}\varphi(a)D(b)$. Conversely the same equation turns any such derivation into the graded algebra map to this square-zero extension. If working nonnegatively, use the subalgebra $A\oplus\varepsilon A^{\ge 1}$. Uniqueness of the algebra map gives uniqueness of $D$.

## Depends on

- [Graded derivations](graded-derivation.md)
- [Free graded-commutative algebras in positive degrees](free-graded-commutative-algebra.md)
- [Nonnegative graded-commutative rational algebras](graded-commutative-q-algebra.md)

## Proof depends on

- [Maps from a free graded-commutative algebra](free-graded-algebra-map-extension.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331. — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §2, differentials on free generators, pp. 278–280; §5, adjoining generators with prescribed differential, pp. 288–289.
- Stephen Halperin, *Lectures on minimal models*, Mémoires de la SMF (N.S.) 9–10 (1983), 1–261 — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Chapter 0, pp. 9–10, and Definition 1.1, p. 13, for the graded sign conventions and the free graded-commutative algebra, exterior in odd degrees and symmetric in even degrees, including degree zero.
