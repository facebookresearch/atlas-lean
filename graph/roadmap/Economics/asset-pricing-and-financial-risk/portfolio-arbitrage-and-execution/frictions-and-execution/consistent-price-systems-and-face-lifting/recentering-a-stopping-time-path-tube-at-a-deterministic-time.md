# Recentering a stopping-time path tube at a deterministic time

**Lemma (Guasoni, Rásonyi and Schachermayer, Appendix proof of Lemma 2.9, pp. 515–516).** Fix $T>0$ and an integer $d\ge 1$, and write $\mathbb R^d_{++}=(0,\infty)^d$. On a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{t\in[0,T]},\mathbb P)$, let $S=(S_t)_{t\in[0,T]}$ be an adapted $\mathbb R^d_{++}$-valued process with continuous sample paths for every $\omega\in\Omega$. Let $\tau$ be an $[0,T]$-valued stopping time and fix $q\in\mathbb Q\cap[0,T)$. Let $f$ be an $\mathcal F_\tau$-measurable random element of the space of continuous paths from $[0,T]$ to $\mathbb R^d_{++}$ starting at $(1,\ldots,1)$, with the uniform topology. Write $f^i$ and $S_t^i$ for the $i$th coordinates of $f$ and $S_t$, respectively. Let $\eta$ be an $\mathcal F_\tau$-measurable positive real random variable. Put $K=\max_{1\le i\le d}\lVert f^i\rVert_\infty\lVert 1/f^i\rVert_\infty$, where $\lVert h\rVert_\infty=\sup_{0\le u\le T}|h(u)|$ for a scalar path $h$. Write $\odot$ for coordinatewise multiplication and $\lVert\cdot\rVert$ for the Euclidean norm.

Consider an outcome with $\tau\le q$ and

$$
\sup_{\tau\le s\le q}\lVert S_s-f(s-\tau)\odot S_\tau\rVert\le\frac{\eta}{2K}.
$$

On this outcome, define the positive continuous center $g_q$ on $[q,T]$ by

$$
g_q^i(s)=S_q^i\frac{f^i(s-\tau)}{f^i(q-\tau)},\qquad 1\le i\le d.
$$

Then $g_q(q)=S_q$. If $\sup_{q\le s\le T}\lVert S_s-g_q(s)\rVert\le\eta/2$, then

$$
\sup_{\tau\le s\le T}\lVert S_s-f(s-\tau)\odot S_\tau\rVert\le\eta.
$$

## Depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof

Positivity and continuity of each $f^i$ give a positive continuous center. The ratio is one at $s=q$, and the formula uses only data known at $q$ on $\{\tau\le q\}$. For $q\le s\le T$, the change in the $i$th coordinate of the center is

$$
g_q^i(s)-f^i(s-\tau)S_\tau^i=\frac{f^i(s-\tau)}{f^i(q-\tau)}\bigl(S_q^i-f^i(q-\tau)S_\tau^i\bigr).
$$

Each coordinate ratio is at most $K$. Squaring and summing the coordinate bounds thus bounds the Euclidean displacement by $K\lVert S_q-f(q-\tau)\odot S_\tau\rVert$. The triangle inequality gives

$$
\lVert S_s-f(s-\tau)\odot S_\tau\rVert\le\lVert S_s-g_q(s)\rVert+K\lVert S_q-f(q-\tau)\odot S_\tau\rVert\le\frac{\eta}{2}+K\frac{\eta}{2K}=\eta.
$$

On $[\tau,q]$, the assumed bound is already at most $\eta$ since $K\ge 1$.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Appendix, proof of Lemma 2.9, p. 515 (the events $C_q$, $G_q$ and $H$) and p. 516 (the recentering estimate and event inclusions); the recentering formula and ratio estimate are written here coordinatewise.
