# Globally attracting equilibrium of extended flow with drop-off

**Theorem 1.** Consider the [interacting flow](extended-flow-with-interactions-and-drop-off.md) with $1\leq\ell\leq n$, all hopping rates positive, all drop-off rates nonnegative and $q,r>0$. Let $H=\{x\in[0,1]^n:Px\in[0,1]^n\}$, where $P$ is the coverage matrix. Write $x(t,a)$ for the solution starting at $a$. The case $q=r=1$ is the [RFMEOD](ribosome-flow-model-of-extended-objects-with-drop-off.md).

Jain and Gupta state that there is exactly one $e\in H$ satisfying $f_{i-1}(e)=f_i(e)+g_i(e)$ at every site $1\leq i\leq n$, that $e\in\operatorname{int}H$, and that

$$\lim_{t\to\infty} x(t,a)=e\qquad\text{for every }a\in H.$$

## Remarks

The source's claims beyond the statement above. In §3.2, Proposition 3, Eq. (16), Jain and Gupta claim the following contraction estimate. For every $\epsilon>0$ and $\tau>0$ there exists $c=c(\tau,\epsilon)>0$ such that, for every $t\geq 0$ and $a,b\in H$,

$$\|x(t+\tau,a)-x(t+\tau,b)\|_1\leq(1+\epsilon)e^{-ct}\|a-b\|_1,\qquad \|u\|_1=\sum_{i=1}^n |u_i|.$$

In §3.3 the authors apply this estimate with $b=e$ in their argument for Theorem 1.

## Depends on

- [Ribosome flow model of extended objects with drop-off](ribosome-flow-model-of-extended-objects-with-drop-off.md)
- [Extended flow with interactions and drop-off](extended-flow-with-interactions-and-drop-off.md)

## Proof depends on

- [Invariance and persistence of reader and coverage densities](invariance-and-persistence.md)

## Sources

- A. Jain and A. K. Gupta, *Modeling transport of extended interacting objects with drop-off phenomenon*, PLOS ONE 17(5) (2022), e0267858, §3.2, Proposition 3 and Eq. (16); §3.3, Theorem 1 and the discussion immediately before and after it; §6, proof of Proposition 3, Eqs. (39)–(44). <https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0267858>
