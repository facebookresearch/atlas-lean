# Vector field of the response threshold colony model

At the state $(N, x, D)$, with
$\Sigma = \sum_k D_k / \theta_k$,

$$N' = N \Bigl(\frac{r N^{s-1}}{b + N^s} - \sum_j \mu_j x_j\Bigr),$$



$$x_i' = \frac{r N^{s-1}}{b + N^s} \Bigl(\frac{D_i / \theta_i}{\Sigma} - x_i\Bigr)
  + \frac{x_i \bigl(D_i / \theta_i - \sum_j x_j D_j / \theta_j\bigr)}{\Sigma} - \mu_i x_i
  + x_i \sum_j \mu_j x_j,$$



$$D_i' = N (\gamma_i - \alpha_i x_i D_i).$$

Any real values of the parameters and the state are allowed: every division by $0$ is read as $0$,
and the powers of $N$ are real powers, with $N^y = |N|^y \cos(\pi y)$ for $N < 0$, $0^0 = 1$ and
$0^y = 0$ for $y \ne 0$.

## Sources

- introduced here, for the model of Y. Kang and G. Theraulaz (Bull. Math. Biol. 78 (2016) 879–915; numbering of arXiv:1511.04769v1, the version read: Section 2, Model (2)), which is stated there for positive parameters, $x$ in the simplex and positive demands.
