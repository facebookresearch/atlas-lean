# Transfer duality for the golden fold

**Lemma (Paulin, Exercise E.50(5), p. 165).** Let $r=(1+\sqrt{5})/2$. Define $G:[0,1]\to[0,1]$ by $G(x)=rx$ for $x<r^{-1}$ and $G(x)=2-rx$ for $x\ge r^{-1}$. For a Lebesgue-integrable function $f:[0,1]\to\mathbb C$, define $Lf$ almost everywhere by summing over all preimages in $[0,1]$:

$$
(Lf)(y)=\frac{1}{r}\sum_{x\in G^{-1}(\{y\})} f(x).
$$

Then for every continuous real-valued function $g$ on $[0,1]$,

$$
\int_0^1 g(G(x))f(x)\,dx=\int_0^1 g(y)(Lf)(y)\,dy,
$$

where both integrals are with respect to Lebesgue measure.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Exercise E.50(5), p. 165.
