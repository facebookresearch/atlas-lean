# Employment shares are log supermodular without comparative advantage

In the [assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md), assume that there is [no comparative advantage](production-without-comparative-advantage.md), $x_{m,n} = h_m k_n$, with $0 = h_0 < h_1 < \cdots < h_M$ and $0 < k_1 \le \cdots \le k_N$, and let $q$ be the social optimum, given by [the threshold formula](queues-and-shadow-values-without-comparative-advantage.md). The fraction of type-$m$ workers employed by type-$n$ firms is

$$ e_{m,n} = e^{-Q_{m+1,n}} \bigl(1 - e^{-q_{m,n}}\bigr) \frac{\nu_n}{\mu_m}, $$

and the fraction of type-$n$ firms employing a type-$m$ worker is $f_{m,n} = e_{m,n} \mu_m / \nu_n$. For all $m_1 < m_2$ and $n_1 < n_2$,

$$e_{m_1,n_1} e_{m_2,n_2} \ge e_{m_1,n_2} e_{m_2,n_1} \quad\text{and}\quad f_{m_1,n_1} f_{m_2,n_2} \ge f_{m_1,n_2} f_{m_2,n_1}.$$

## Depends on

- [Queues and shadow values without comparative advantage](queues-and-shadow-values-without-comparative-advantage.md)

## Proof depends on

- [Queues and shadow values without comparative advantage](queues-and-shadow-values-without-comparative-advantage.md): its formulas give

    $$e_{m,n} = \bigl(\min\{\bar k_{m+1}, k_n\} - \min\{\bar k_m, k_n\}\bigr) \frac{\nu_n}{\mu_m k_n},$$

    which is positive exactly when $k_n > \bar k_m$. If $e_{m_2,n_1} = 0$ there is nothing to prove. Otherwise $k_{n_2} \ge k_{n_1} > \bar k_{m_2} \ge \bar k_{m_1+1}$, so $e_{m_1,n} = (\bar k_{m_1+1} - \bar k_{m_1})\,\nu_n/(\mu_{m_1} k_n)$ for $n \in \{n_1, n_2\}$, and the first inequality reduces to $\min\{\bar k_{m_2+1}, k_{n_2}\} \ge \min\{\bar k_{m_2+1}, k_{n_1}\}$, which holds because $k_{n_2} \ge k_{n_1}$. The second inequality is the first multiplied by $\mu_{m_1}\mu_{m_2}/(\nu_{n_1}\nu_{n_2}) > 0$.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Proposition 6 in Section VI.B and its proof in the Appendix (the employment share (A3)). The proof in the source shows the weak inequality stated here.
