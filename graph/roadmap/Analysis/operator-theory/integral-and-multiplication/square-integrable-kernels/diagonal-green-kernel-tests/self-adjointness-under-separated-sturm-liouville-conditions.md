# Self-adjointness under separated Sturm–Liouville conditions

**Theorem (Teschl, §9.2, Theorem 9.6, p. 223).** Let $I=(a,b)\subseteq\mathbb R$ and $H=L^2(I,r\,dx;\mathbb C)$, with $1/p,q,r$ real and locally integrable on $I$ and $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=(-(u^{[1]})'+qu)/r$. Let $D_{\max}$ consist of $u\in H$ with $u,u^{[1]}$ locally absolutely continuous and $\tau u\in H$. For $f,g\in D_{\max}$ and $e\in\{a,b\}$, write $W_e(f,g)$ for the one-sided limit at $e$ of $f g^{[1]}-f^{[1]}g$.

At each endpoint where $W_e$ is not identically zero on $D_{\max}\times D_{\max}$, choose a real $v_e\in D_{\max}$ with $W_e(v_e,h)\ne 0$ for some $h\in D_{\max}$. Let $A$ act by $Au=\tau u$ on the vectors in $D_{\max}$ satisfying $W_e(v_e,u)=0$ at each endpoint with such a choice; impose no condition at an endpoint where $W_e$ vanishes identically. Then $A$ is self-adjoint on $H$.

The Lagrange identity and Lemma 9.5 give symmetry: the separated conditions make each endpoint term vanish on the domain. In the reverse inclusion, the proof of Theorem 9.6 tests the adjoint domain with vectors that agree with $v_e$ near the chosen endpoint and vanish near the other endpoint, recovering each imposed condition separately.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.1)–(9.7), pp. 217–218, and Lemma 9.5, (9.16), p. 222; §9.2, Theorem 9.6, p. 223 (including its proof and the preceding boundary-form discussion).
