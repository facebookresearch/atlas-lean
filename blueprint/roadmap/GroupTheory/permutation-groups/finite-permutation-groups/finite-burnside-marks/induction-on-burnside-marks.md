# Additive induction on Burnside marks

Let $G$ be finite and $H,K\leq G$. For a finite left $H$-set $X$, use the
balanced quotient $G\times_H X$ with $(gh,x)\sim(g,hx)$ and let
$\operatorname{ind}_H^G:A(H)\to A(G)$ be its additive extension. For an element
$a\in A(H)$, the $K$-mark of $\operatorname{ind}_H^G a$ is

$$
m_G(\operatorname{ind}_H^G a)([K])
  =\sum_{gH\in(G/H)^K} m_H(a)([g^{-1}Kg]).
$$

The subgroup on the right is in $H$, and its $H$-conjugacy class does not
depend on the representative $g$.

More precisely, the fixed-point set $(G\times_H X)^K$ maps to $(G/H)^K$,
equivariantly for $W=N_G(K)/K$. For a representative $gH$ of a $W$-orbit
of fixed cosets, the fiber is $X^{g^{-1}Kg}$, with its action of the
stabilizer $Q_g=(N_G(K)\cap gHg^{-1})/K\leq W$ by conjugation through $g$:
$nK$ acts as $g^{-1}ng$. The part over that orbit is
$W\times_{Q_g} X^{g^{-1}Kg}$ as a $W$-set.

## Proof sketch

The projection is $[g,x]\mapsto gH$. A coset is $K$-fixed exactly when
$g^{-1}Kg\leq H$. Within its fiber the map $x\mapsto[g,x]$ gives a bijection,
and applying $k\in K$ corresponds to applying $g^{-1}kg$ to $x$. The
normalizer preserves the fixed-point set and its action descends through $K$.
Restricting to the coset stabilizer gives the action stated above; it is
well-defined because $g^{-1}Kg$ fixes every point of the fiber. Over its
$W$-orbit, the isomorphism is $[nK,x]\mapsto[ng,x]$. Counting the fibers
gives the sum over **fixed cosets**, not over normalizer orbits without
multiplicities. Balanced induction commutes with disjoint union, so the
count extends by additivity to virtual actions. This is not a multiplicative norm.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Normalizer of a subset of a group](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)

## Proof depends on

- [An orbit is in bijection with the cosets of the stabilizer](../../group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)

## Sources

- Serge Bouc, *Burnside rings*, in *Handbook of Algebra*, vol. 2 (2000) — [author copy](https://www.lamfa.u-picardie.fr/bouc/burnamscorr.pdf), §2.2, balanced induction and Proposition 2.2.1(3), author pp. 2–3; §3.1 and Proposition 3.1.3(3), author pp. 5–6.
