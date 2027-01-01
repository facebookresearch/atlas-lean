# Late-time values determine the coefficients of an exponential sum

Let $Q\subset[0,\infty)$ be locally finite: every bounded interval contains only finitely many points of $Q$. Let $(c_q)_{q\in Q}$ and $(c'_q)_{q\in Q}$ be complex families such that, for some $t_0>0$, the sums $\sum_{q\in Q}|c_q|e^{-t_0q}$ and $\sum_{q\in Q}|c'_q|e^{-t_0q}$ are finite, and put

$$F(t)=\sum_{q\in Q}c_qe^{-tq},\qquad F'(t)=\sum_{q\in Q}c'_qe^{-tq}\qquad(t\ge t_0),$$

both absolutely convergent. Let $t_j\ge t_0$ be times with $t_j\to\infty$. If $F(t_j)=F'(t_j)$ for every $j$, then $c_q=c'_q$ for every $q\in Q$.

## Depends on

- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the real exponential.
- Absolutely convergent sums over a countable index set (plain text).

## Proof depends on

- Every nonempty subset of a locally finite subset of $[0,\infty)$ has a least element; so if some point of $Q$ exceeds $q_0$, there is a least such point, at a positive distance $\delta$ from $q_0$; the bound $e^{-t(q-q_0)}\le e^{-(t-t_0)\delta}e^{-t_0(q-q_0)}$ for $q-q_0\ge\delta>0$ and $t\ge t_0$ (plain text).

## Expansion

- Formalize the uniqueness of the coefficients of a locally finite exponential sum from late-time values.

## Sources

- The result is derived here.
