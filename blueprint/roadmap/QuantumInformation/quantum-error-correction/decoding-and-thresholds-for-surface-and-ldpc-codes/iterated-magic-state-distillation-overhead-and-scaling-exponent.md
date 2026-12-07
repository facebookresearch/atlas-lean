# Iterated magic-state distillation overhead and polylogarithmic scaling exponent

Concatenating $r$ rounds of an $n$-to-$k$ distillation protocol with $\varepsilon_{\mathrm{out}} \le C \varepsilon^d$ ($d \ge 2$) suppresses input error $\varepsilon_0 \le \varepsilon_{\mathrm{th}}$ below $\varepsilon > 0$ using $O(\log^\gamma(1/\varepsilon))$ raw states per output, with $\gamma = \log_d(n/k)$ ($\log_3 15 \approx 2.465$ for $15$-to-$1$).

Let a single-round magic-state distillation subroutine take $n$ independent noisy magic states of error rate $\varepsilon_0 \in (0, 1)$, succeed with probability $p_{\mathrm{acc}}(\varepsilon_0) \ge p_{\min} > 0$ with $1 - p_{\mathrm{acc}}(\varepsilon_0) = O(\varepsilon_0)$, and on acceptance output $k \ge 1$ magic states ($n > k$) each having error rate $\varepsilon_1 \le C \varepsilon_0^d$ for integer order $d \ge 2$ and constant $C > 0$. Define the threshold $\varepsilon_{\mathrm{th}} = \frac{1}{2} C^{-1/(d-1)}$.

(Bravyi–Kitaev 2005, Section IV; Bravyi–Haah 2012, Section II) Suppose the initial raw error satisfies $0 < \varepsilon_0 \le \varepsilon_{\mathrm{th}}$, and let $\varepsilon \in (0, \varepsilon_0)$ be a target final error rate.

**(1) Doubly exponential error suppression.** After $r \ge 1$ concatenated rounds, the output error $\varepsilon_r$ satisfies

$$
\varepsilon_r \le C^{-1/(d-1)}\bigl(C^{1/(d-1)} \varepsilon_0\bigr)^{d^r} \le C^{-1/(d-1)}\, 2^{-d^r},
$$

so $r = \left\lceil \log_d \log_2\!\bigl(1 / (C^{1/(d-1)} \varepsilon)\bigr) \right\rceil$ rounds suffice to guarantee $\varepsilon_r \le \varepsilon$.

**(2) Polylogarithmic raw-state overhead.** Because each round consumes $n / k$ input states per accepted output (up to a bounded factor from the acceptance probability $p_{\mathrm{acc}} \to 1$ at higher rounds), the expected number of raw magic states per distilled output scales as

$$
N_{\mathrm{raw}}(\varepsilon) = O\!\left(\left(\frac{n}{k}\right)^r\right) = O\!\left(\log^\gamma\!\left(\frac{1}{\varepsilon}\right)\right), \qquad \gamma = \log_d\!\left(\frac{n}{k}\right).
$$

For the Bravyi–Kitaev $15$-to-$1$ protocol ($n = 15, k = 1, d = 3, C \approx 35$), $\gamma = \log_3 15 \approx 2.465$; for the Bravyi–Haah $[[3k+8, k, 2]]$ family ($d = 2$), $\gamma = \log_2(3 + 8/k) \to \log_2 3 \approx 1.585$ from above.

## Proof sketch

Set $u_r = C^{1/(d-1)} \varepsilon_r$. The recurrence $\varepsilon_{r+1} \le C \varepsilon_r^d$ becomes $u_{r+1} \le u_r^d$, giving $u_r \le u_0^{d^r} \le 2^{-d^r}$ whenever $u_0 \le 1/2$ (i.e., $\varepsilon_0 \le \frac{1}{2} C^{-1/(d-1)}$). Solving $2^{-d^r} \le C^{1/(d-1)}\varepsilon$ yields $d^r = \Theta(\log(1/\varepsilon))$, so $(n/k)^r = (d^r)^{\log_d(n/k)} = \Theta(\log^{\log_d(n/k)}(1/\varepsilon))$. Since $p_{\mathrm{acc}}(\varepsilon_j) = 1 - O(\varepsilon_j)$ converges super-exponentially to $1$, the product $\prod_{j=0}^{r-1} p_{\mathrm{acc}}(\varepsilon_j)^{-1}$ is uniformly bounded by a constant independent of $r$.

## Depends on

- [Magic states](../fault-tolerant-gates/magic-state.md)
- [Fifteen-to-one distillation of $H$-type magic states](../fault-tolerant-gates/fifteen-to-one-distillation-of-h-type-magic-states.md)
- [Triorthogonal matrices and Bravyi–Haah magic-state distillation codes](triorthogonal-matrices-and-bravyi-haah-distillation-codes.md)

## Proof depends on

- [Fifteen-to-one distillation of $H$-type magic states](../fault-tolerant-gates/fifteen-to-one-distillation-of-h-type-magic-states.md)
- [Triorthogonal matrices and Bravyi–Haah magic-state distillation codes](triorthogonal-matrices-and-bravyi-haah-distillation-codes.md)

## Sources

- S. Bravyi and A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*, Phys. Rev. A 71 (2005), 022316, Section IV. <https://doi.org/10.1103/PhysRevA.71.022316>
- S. Bravyi and J. Haah, *Magic-state distillation with low overhead*, Phys. Rev. A 86 (2012), 052329, Section II. <https://doi.org/10.1103/PhysRevA.86.052329>
