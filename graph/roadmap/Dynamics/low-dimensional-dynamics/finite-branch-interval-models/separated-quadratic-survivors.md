# The quadratic survivor beyond parameter four

For $Q_a(x)=ax(1-x)$ with $a>4$, some points leave $[0,1]$ on the first step. Those that never leave form a Cantor set on which a binary word determines an orbit even at the branch endpoints. This contrasts with $a=4$, where the survivor fills the interval and the inverse branches meet.

## Expansion

- Put $c_\pm=(1\pm\sqrt{1-4/a})/2$. The two components of $Q_a^{-1}[0,1]$ are $[0,c_-]$ and $[c_+,1]$, each mapping homeomorphically onto $[0,1]$. The minimum absolute derivative on them is $\sqrt{a(a-4)}$, in particular at least 4 for $a\ge8$, but not uniformly greater than 1 for all $a>4$. In the coordinate $x=H(t)=\sin^2(\pi t/2)$, the two inverse branches are $v(t)=\pi^{-1}\arcsin(k\sin(\pi t/2))$ and $1-v(t)$, with $k=2/\sqrt a<1$. Their Lipschitz constant is at most $k/2=1/\sqrt a$, since $\cos^2 u\le1-k^2\sin^2 u$ in the derivative formula.
- For $K_a=\bigcap_{n\ge0} Q_a^{-n}[0,1]$, the $2^n$ closed intervals for the first $n$ symbols are disjoint. In the $t$ coordinate their diameters are at most $a^{-n/2}$. Nested intersections decode every binary word, and separation gives a unique word for every survivor: this is a homeomorphism conjugating $Q_a|_{K_a}$ to the one-sided full shift. Thus $K_a$ is Cantor and has zero length: the $t$-cover has total length at most $(2/\sqrt a)^n$ and $H$ is Lipschitz. For $0<a\le4$ the unit interval maps into itself, so this separated survivor does not occur.
- The nonwandering set of the map on **the real line** is precisely $K_a$. Dense periodic names give the inclusion from the survivor. An escaping point eventually has a negative iterate and subsequent values tend to $-\infty$: for $y<0$, $Q_a(y)\le ay$. Continuity gives uniform escape on a small neighbourhood after that finite prefix; shrink the neighbourhood to exclude the finitely many early returns as the escaping point is not periodic.
- On the **compact restriction** the topological entropy is $\ln2$ (there are $2^n$ words of length $n$). Decoding fair coin tosses gives its unique invariant probability attaining that entropy: for any invariant law the symbol generator bounds its rate by $H_n/n\le\ln2$ for every $n$, and equality requires every word to have weight $2^{-n}$. This probability is singular to interval length, not the absolutely continuous law at four.

## Depends on

- [The full tent and the quadratic map at four](tent-and-quadratic-at-four.md) (the interval coordinate $H$)
- [Topological entropy](../../topological-symbolic-dynamics/topological-entropy/topological-entropy.md)
- [The one-sided shift](../../ergodic-theory/mixing/shift.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Finite forward generators](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Entropy of a Bernoulli shift](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)
- [Monotone escape below the quadratic map's fixed points](monotone-escape-below-quadratic-fixed-points.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), E.101(3ii, 5), pp. 375–376, 395–397. The Euclidean derivative proof there assumes $a\ge8$; p. 395 distinguishes that estimate from the wider range of the conjugacy.
- Y.-C. Chen, [*Antiintegrability for the Logistic Maps*](https://doi.org/10.1007/s11401-005-0413-4), *Chinese Annals of Mathematics, Series B* **28** (2007), §1, pp. 219–220 (the survivor and its itinerary for $a>4$). The inverse-branch estimate above works in angle coordinates rather than requiring uniform Euclidean expansion at each step.
