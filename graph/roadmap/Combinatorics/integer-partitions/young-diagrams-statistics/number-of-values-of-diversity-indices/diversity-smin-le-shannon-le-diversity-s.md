# Bounds on the Shannon index in terms of the maximal frequency

Let $I \ge 2$ be a natural number and let $p = (p_1, \dots, p_I)$ be a probability vector: real numbers $p_i \ge 0$ with $\sum_i p_i = 1$, at least two of them non-zero. Let $M = \max_i p_i$ and let $S = -\sum_i p_i \log p_i$ be the Shannon index, with $0 \log 0 = 0$. Then

$$S_{\min}(M) \le S \le S_{\max}(I, M),$$

where, with $f = \lfloor 1/M \rfloor$,

$$S_{\min}(M) = fM \log \frac{1}{M} + (1 - fM) \log \frac{1}{1 - fM}, \qquad S_{\max}(I, M) = M \log \frac{1}{M} + (1 - M) \log \frac{I - 1}{1 - M},$$

where the term $(1 - fM)\log(1/(1 - fM))$ is $0$ when $fM = 1$.

## Remarks

The source's Proposition 2 gives the lower bound as $\lfloor M^{-1} \rfloor M \log \frac{1}{M} + (1 - \lfloor M^{-1} \rfloor M) \log \big(\frac{1}{1 - \lfloor M^{-1} \rfloor M}\big)$, which it then defines as $S_{\min}(M)$ (its Eq. (3) prints the closing floor bracket after the $M$ outside the last fraction), and it notes that $S_{\min}$ stays continuous at the boundaries $M = \frac{1}{2}, \frac{1}{3}, \dots, \frac{1}{I-1}$ of its intervals (and at $M = \frac{1}{I}$) (Section 2, before Theorem 3).

## Expansion

Derived here, not stated in the source: at $M = \frac1k$, $\lfloor M^{-1} \rfloor = k$ and $kM = 1$; as $M \to \frac1k$ from below the term $(1 - kM)\log\frac{1}{1-kM}$ tends to $0$, so continuity there takes that term to be $0$.

## Sources

- Bradley K. Moon and Noah A. Rosenberg, "Integer Sequences for Diversity Statistics", Journal of Integer Sequences 29 (2026), Article 26.1.5, Proposition 2 (quoting Aw and Rosenberg, Corollary 3.16), and Section 2 (Eq. (3) and the continuity of $S_{\min}$, before Theorem 3).
