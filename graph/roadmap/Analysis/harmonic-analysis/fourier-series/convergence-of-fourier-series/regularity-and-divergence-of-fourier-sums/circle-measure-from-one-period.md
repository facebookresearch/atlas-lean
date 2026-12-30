# From one period of Lebesgue measure to circle measure

Let $T>0$ and $a\in\mathbb R$. Write $G=\mathbb R/T\mathbb Z$ and let $q:\mathbb R\to G$ send a real number to its class modulo $T$. Equip $G$ with Haar measure $\mu$ of total mass $T$, and write $\lambda$ for Lebesgue measure on $\mathbb R$.

The map $q$ is measurable and preserves measure from $\lambda$ restricted to $(a,a+T]$ to $\mu$. That is, for every Borel set $A\subseteq G$,

$$
\lambda\bigl((a,a+T]\cap q^{-1}(A)\bigr)=\mu(A).
$$

## Sources

- The Mathlib Community, [`AddCircle.measurePreserving_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean#L91-L95).
