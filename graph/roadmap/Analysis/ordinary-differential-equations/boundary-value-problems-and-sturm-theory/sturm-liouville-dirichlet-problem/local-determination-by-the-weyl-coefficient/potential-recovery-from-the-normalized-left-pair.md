# Potential recovery from the normalized left pair

**Lemma (Teschl, §9.4, last step of the proof of Theorem 9.21, p. 241).** Let $q_0,q_1$ be real locally integrable potentials on $(a,b)$ with regular left endpoint $a$. Fix $z\in\mathbb C$, $d\in(a,b)$, and a common real angle $\alpha$. For $j=0,1$, let $s_j,c_j$ solve $-u''+q_j u=zu$ at this fixed $z$, with initial value and derivative $(\sin\alpha,\cos\alpha)$ and $(\cos\alpha,-\sin\alpha)$ at $a$, respectively. If $s_1c_0=s_0c_1$ throughout $(a,d)$, then $q_0=q_1$ almost everywhere on $(a,d)$.

## Proof

On every open interval where both $s_j$ are nonzero, the hypothesis gives $c_0/s_0=c_1/s_1$. The Wronskian $c_js_j'-c_j's_j$ equals $1$ by its constancy and the initial data. Differentiating the quotient identity therefore gives $-1/s_0^2=-1/s_1^2$. Differentiating $s_0^2=s_1^2$ gives $s_0'/s_0=s_1'/s_1$, and differentiation almost everywhere gives $s_0''/s_0=s_1''/s_1$. The differential equations identify these last quotients with $q_j-z$.

Each $s_j$ is nontrivial and has only isolated zeros in $(a,d)$: an accumulation of zeros in the interval would give both zero value and zero derivative there, contradicting initial-value uniqueness. The omitted zero sets are therefore null, so the equality holds almost everywhere on the entire segment.

## Depends on

- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=253), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.4, proof of Theorem 9.21, p. 241; §9.1, (9.5)–(9.6) and Theorem 9.1, pp. 218–219.
