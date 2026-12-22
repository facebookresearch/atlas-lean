# Sum rate of parallel Gaussian modes in bits

For a finite set $\iota$ of modes, gains $\lambda : \iota \to \mathbb{R}$ and powers $p : \iota \to \mathbb{R}$, the sum rate in bits is

$$R_\lambda(p) = \sum_{i \in \iota} \frac{\log(1 + \lambda_i p_i)}{2 \log 2},$$

where $\log$ is the natural logarithm, with Mathlib's conventions $\log x = \log \lvert x \rvert$ for $x \ne 0$ and $\log 0 = 0$, which matter only when some $1 + \lambda_i p_i \le 0$.
