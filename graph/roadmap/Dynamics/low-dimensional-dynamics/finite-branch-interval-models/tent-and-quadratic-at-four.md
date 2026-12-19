# The full tent and the quadratic map at four

The quadratic $Q(x)=4x(1-x)$ preserves a probability that puts much more mass near the ends of $[0,1]$ than near its middle. In a different coordinate that probability is just length, and the map is a fold with two straight sides. Changing interval coordinates loses no points. Recording the side of the fold is a different operation: the two closed sides meet.

## Expansion


- For $T(t)=2\min(t,1-t)$ the inverse branches are $y\mapsto y/2$ and $y\mapsto 1-y/2$. A composition specified by $n$ branch choices takes $[0,1]$ onto one closed dyadic interval of length $2^{-n}$, on which $T^n$ is affine onto $[0,1]$ with slope $\pm2^n$.
- Assign $1/2$ to the right side in the forward itinerary. For length $m$, a word cell $C$ of depth $n$ and a Borel tail set $B$, inverse rescaling gives $m(C\cap T^{-n}B)=2^{-n}m(B)$. In particular $T$ preserves $m$. The nested closed cells decode all infinite words, and two words can represent the same point only over a preimage of $1/2$. Discarding the backward orbit of $\{0,1/2,1\}$ and its names gives a measured isomorphism with the fair one-sided binary shift, hence mixing.
- The map $H(t)=\sin^2(\pi t/2)$ is increasing from $[0,1]$ onto $[0,1]$, with inverse $2\arcsin(\sqrt{x})/\pi$. The double-angle identity gives $Q(H(t))=H(T(t))$ on both laps, including their common endpoint: this is a topological conjugacy on the whole interval.
- The distribution function of $H_*m$ is $H^{-1}$, so its density on $(0,1)$ is $1/(\pi\sqrt{x(1-x)})$, without endpoint atoms. It mixes and has entropy $\ln 2$. This is the unique law of maximum entropy for $Q$: the separating tent itineraries give a finite forward generator, so for each invariant law its rate is at most $H_n/n\le\ln 2$ for every $n$, where $H_n$ is the entropy of the $n$-letter word. Attaining the bound forces every word to have mass $2^{-n}$, determining length in tent coordinates.
- Each lap of $T^n$ crosses the diagonal once for $n\ge1$: its endpoint values are 0 and 1 in some order and its slope is not 1. No shared interior lap endpoint is a fixed point of $T^n$. Thus both $T^n$ and $Q^n$ have $2^n$ fixed points in the interval, counting **periods dividing** $n$. At $n=3$, six of the eight have least period three, so the period-three implication applies.
- The [inverse-branch mass calculation](equal-inverse-branch-masses-for-the-quadratic-map-at-four.md) proves invariance of $\mu=H_*m$ directly, without the conjugacy calculation. For a closed interval $J$, write $J_-=Q^{-1}(J)\cap[0,1/2]$ and $J_+=Q^{-1}(J)\cap[1/2,1]$. Then $\mu(J_-)=\mu(J_+)=\tfrac12\mu(J)$ and $\mu(J_-\cap J_+)=0$, so $\mu(Q^{-1}(J))=\mu(J)$. Agreement on closed intervals gives agreement on all Borel sets.

## Depends on

- [The one-sided shift](../../ergodic-theory/mixing/shift.md)
- [Isomorphism modulo null sets](../../ergodic-theory/kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Strong mixing](../../ergodic-theory/mixing/is-mixing.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [One-sided Bernoulli mixing](../../ergodic-theory/mixing/is-mixing-shift.md)
- [Entropy of a Bernoulli shift](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)
- [Finite forward generators](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Entropy under measured isomorphism](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)
- [Period three implies all periods](../li-yorke-period-three-implies-periods.md)
- [Equal inverse-branch masses for the quadratic map at four](equal-inverse-branch-masses-for-the-quadratic-map-at-four.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), E.6.28 and hints, pp. 54, 56 (length on the fold).
- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), E.4, pp. 28–30; E.11, p. 65; E.101(4), pp. 375, 395. The change of coordinate relates the density calculation to the tent; its affine laps give the count for all iterates.
