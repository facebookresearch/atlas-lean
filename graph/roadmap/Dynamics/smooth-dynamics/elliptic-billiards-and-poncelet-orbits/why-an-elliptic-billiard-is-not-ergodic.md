# Why an elliptic billiard is not ergodic

At each collision in an ellipse, record the boundary point $q$ and the inward unit velocity $v$ just after reflection. The collision map $T$ follows this chord to the next boundary point and reflects across its tangent. On the open phase cylinder, $T$ preserves the standard collision probability $d\mu=(2L)^{-1}\sin\theta\,ds\,d\theta$, where $L$ is the perimeter, $s$ is arclength and $0<\theta<\pi$ is the angle from the oriented tangent. The map $T$ is **not ergodic with respect to $\mu$**. There are open families of trajectories distinguished by a conserved quantity, whether or not the trajectories close up.

Take the boundary to be $q^{\mathsf T}Dq=1$, where $D=\operatorname{diag}(a^{-2},b^{-2})$ and $a>b>0$. The vector $Dq$ is normal to the boundary. The quantity $J(q,v)=|v\cdot Dq|$ is the absolute normal component of the velocity multiplied by the length of this normal vector. To see what happens on a flight from $q$ to $q'=q+t v$ with $t>0$, subtract the two boundary equations. The result is

$$
2v\cdot Dq=-t\,v\cdot Dv,\qquad v\cdot Dq'= -v\cdot Dq.
$$

Reflection at $q'$ reverses the component along $Dq'$ and preserves the tangential component. Thus $J$ does not change upon passing to the next outgoing state.

This invariant identifies the caustic in the near-tangent region. Put $\lambda=a^2b^2J^2$, and let $n=(-v_2,v_1)$, $p=n\cdot q$, so that the flight line is $n\cdot x=p$. Expanding in coordinates and using the boundary equation gives

$$
p^2=a^2n_1^2+b^2n_2^2-\lambda.
$$

When $0<\lambda<b^2$, the right side is the squared maximum of $n\cdot x$ on the confocal ellipse with semiaxes $\sqrt{a^2-\lambda},\sqrt{b^2-\lambda}$: parametrise that ellipse by cosine and sine and use $\|n\|=1$. The line is therefore a supporting tangent, at its maximum or its minimum. The smaller ellipse lies strictly inside the table, so the point of tangency belongs to the chord itself. Every succeeding chord is tangent to this **same** ellipse. This does not assert that every trajectory has an elliptic caustic.

One invariant level alone could have probability zero. Instead look at the open set $\lambda<b^2/2$. At $q=(a,0)$ one has $\lambda=b^2v_1^2$: it is small on chords close to tangency and equals $b^2$ for the inward normal chord. By continuity the sets $\lambda<b^2/2$ and $\lambda>b^2/2$ each contain a nonempty open subset of the phase cylinder. Both have positive collision probability because its density is positive there. The first set equals its preimage under $T$, so its probability is strictly between zero and one. The same invariant-set argument works for the circular table $a=b$; in that case the inner circles are concentric.

## Depends on

- [Is Billiard Table](../undecidable-billiard-trajectory-problems/is-billiard-table.md)
- [Billiard Flow](../undecidable-billiard-trajectory-problems/billiard-flow.md)

## Proof depends on

- [Points on a confocal caustic of an ellipse](on-caustic.md)
- [Parametrising an ellipse](ellipse-point.md)
- [Ergodicity and trivial invariant events](../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md)

## Expansion

Describe the boundary section of the unit-speed billiard flow in a smooth strictly convex table: an outgoing state returns at the next collision, giving the map on the open phase cylinder. Derive the probability this return map preserves, including the sine factor for the angle measured from the tangent (Benoist and Paulin, §2.5, Proposition 2.8). These are the two prerequisites for the statement; the confocal caustic enters only in the proof.

## Sources for the elliptic collision integral

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §2.5, Proposition 2.8, pp. 13–14 (collision measure); E.4.24, p. 35, and its indication on p. 36 (confocal caustics obstruct ergodicity). The coordinate computation above supplies the conservation step in that indication.
- M. Bialy and S. Tabachnikov, [“Dan Reznik’s identities and more”](https://doi.org/10.1007/s40879-020-00428-7), *European Journal of Mathematics* **8** (2022), no. 4, 1341–1354. In the [arXiv:2001.08469v2 copy](https://arxiv.org/abs/2001.08469v2), see §3, Lemma 3.1 and the paragraph following its proof, pp. 3–4 (support function of the ellipse and the Joachimsthal integral $J$). The argument here needs no periodic-orbit hypothesis.
