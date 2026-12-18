# Common symmetric restriction at an interior cut

On an open interval $I=(a,b)$ take real coefficients with $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A_0$ be the compactly supported restriction of $\tau f=r^{-1}(-(pf')'+qf)$ in $L^2(I,r\,dx)$: its vectors are the compactly supported members of the maximal domain, where $f,pf'$ have locally absolutely continuous representatives and $\tau f\in L^2(I,r\,dx)$. Fix $a<c<b$ and identify the weighted Hilbert space with the orthogonal sum of those on $(a,c)$ and $(c,b)$. The restriction of $\tau$ to maximal-domain functions compactly supported away from $a,c,b$ is the direct sum of the compactly supported restrictions $A_{0,ac}\oplus A_{0,cb}$. Each of its defect indices is at most four. Any self-adjoint extension of $A_0$ and the direct sum of self-adjoint extensions of $A_{0,ac}$ and $A_{0,cb}$ both extend this same symmetric restriction. Writing $S$ for that restriction, its defect indices are $d_\pm(S)=\dim\ker(S^*\mp iI)$; an extension agrees with $S$ on $D(S)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/orthonormal-bases/hilbert-direct-sum-finite.md): the inner product on the two pieces is the sum of their weighted inner products; the single cut point has measure zero.

## Proof depends on

- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md): for $S=S_1\oplus S_2$ on $D(S_1)\times D(S_2)$, test its adjoint pairing on $(x_1,0)$ and $(0,x_2)$. This forces $y_j\in D(S_j^*)$ and the two representing components to be $S_j^*y_j$; conversely these two identities add to the required pairing on the full product domain. Thus each defect space of $S$ is the direct sum of the two defect spaces for the same sign.
- [Defect indices count limit-circle ends](defect-indices-count-limit-circle-ends.md): each summand contributes at most two dimensions to either defect space. Both the whole-interval operator and the independent subinterval realizations agree with the differential expression on the cut restriction, whose elements vanish near the cut.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, proof of Theorem 9.11 after (9.34), second paragraph, p. 229, with the compactly supported domain (9.11) on p. 220 and the defect indices (2.104) on p. 91. Density of each compactly supported restriction is Lemma 9.4, p. 220.
