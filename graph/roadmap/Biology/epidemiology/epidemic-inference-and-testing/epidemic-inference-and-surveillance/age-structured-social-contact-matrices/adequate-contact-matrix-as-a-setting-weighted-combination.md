# Adequate contact matrix as a setting-weighted combination

Let the age classes form a finite nonempty set, with $N_a > 0$ individuals in class $a$. The settings $k$ are households, schools, workplaces and the general community, indexed $0, 1, 2, 3$ in that order. For each setting let $M^k$ be a matrix with entries $M^k_{ab} \ge 0$ (the relative frequency of contacts of an individual of age $a$ with individuals of age $b$ in setting $k$) and entry sum $\sum_{a,b} M^k_{ab} > 0$. In the community, $M^3_{ab} = c_a N_b$ for some $c_a \ge 0$. Let $r_k \ge 0$ with $\sum_k r_k = 1$ be the fraction of effective contacts in setting $k$, and let $\beta \ge 0$ (transmissibility) and $\gamma > 0$ (recovery rate).

The setting weights are $\omega_k = r_k / \sum_{a,b} M^k_{ab}$, normalized by unweighted entry sums, and the adequate contact matrix is $M = \sum_k \omega_k M^k$. For a matrix $A$ and prevalences $I_b$, the force of infection is $\lambda_a = \beta \sum_b A_{ab}\, I_b / N_b$, and the new-infection matrix at the disease-free state is $F^A_{ab} = \beta N_a A_{ab} / N_b$. Write $F = F^M$, $D = \mathrm{diag}(N_a)$, $V = \gamma\, \mathrm{Id}$, $K = F V^{-1}$, $\rho$ for the spectral radius (the largest modulus of a complex eigenvalue), and $R_0(F, V) = \rho(F V^{-1})$.

Then:

1. $\omega_k \ge 0$ and $\omega_k \sum_{a,b} M^k_{ab} = r_k$ for every $k$; $M_{ab} = \sum_k \omega_k M^k_{ab} \ge 0$; and $\sum_{a,b} M_{ab} = 1$.
2. For every prevalence path $I(t)$, the force of infection of $M$ at time $t$ is $\lambda_a(t) = \beta \sum_b M_{ab}\, I_b(t) / N_b$; for every $s > 0$, replacing $M$ by $sM$ and $\beta$ by $\beta/s$ leaves the force of infection unchanged.
3. $M^3_{ab} = c_a N_b$; $M^3$ has rank at most $1$, and rank exactly $1$ when $c \ne 0$.
4. Population-weighted normalization gives a different matrix: if $\omega'_k \sum_{a,b} N_a M^k_{ab} = q\, r_k$ for every $k$ with some $q > 0$, and there are settings $k$, $l$ with $r_k, r_l > 0$ and $\sum_{a,b} N_a M^k_{ab} / \sum_{a,b} M^k_{ab} \ne \sum_{a,b} N_a M^l_{ab} / \sum_{a,b} M^l_{ab}$, then $\sum_k \omega'_k M^k \ne M$.
5. The map $J \mapsto (N_a \lambda_a(J))_a$, with $\lambda$ the force of infection of $M$ at prevalences $J$, has derivative $F$ at $0$.
6. $D$ is invertible, $F = \beta\, D M D^{-1}$, $K_{ab} = (\beta/\gamma)\, N_a M_{ab} / N_b$, $K = (\beta/\gamma)\, D M D^{-1}$, and $D M D^{-1}$ and $M$ have the same complex spectrum; $R_0(F, V) = \rho(K)$ and $R_0(F, V) = (\beta/\gamma)\, \rho(M)$.
7. Under fully homogeneous mixing with contact rate $\kappa \ge 0$, $H_{ab} = \kappa\, N_b / \sum_{a'} N_{a'}$: $H$ is the outer product of the constant vector $\kappa / \sum_{a'} N_{a'}$ with $N$, has rank at most $1$ and rank exactly $1$ when $\kappa \ne 0$, $\rho(H) = \kappa$, and $R_0(F^H, V) = \beta \kappa / \gamma$.

## Sources

- L. Fumanelli, M. Ajelli, P. Manfredi, A. Vespignani, S. Merler, "Inferring the structure of social contacts from demographic data in the analysis of infectious diseases spread", PLoS Computational Biology 8(9) (2012) e1002673, Materials and Methods, "Computing contact matrices" and "SIR model with heterogeneous mixing patterns", Eq. (1), <https://doi.org/10.1371/journal.pcbi.1002673> (PMC3441445).
