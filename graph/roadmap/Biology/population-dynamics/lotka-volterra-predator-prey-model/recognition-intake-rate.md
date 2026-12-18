# Energy intake rate of the prey recognition diet

For parameters `P` (search time
$\tau_s$, encounter probabilities $p_1, p_2$, energies $e_1, e_2$, handling times $h_1, h_2$ and
recognition time $\tau_r$), the probability $q_A$ of attacking an encountered prey at once,
without recognizing it, and the probability $q_{A2}$ of attacking a prey recognized as type $2$,
the rate $(p_1 e_1 + p_2 e_2 a) / D$, where $a = q_A + (1 - q_A) q_{A2}$ and
$D = \tau_s + p_1 h_1 + p_2 h_2 a + (p_1 + p_2) \tau_r (1 - q_A)$, with the value $0$ when
$D = 0$: a predator that finds a prey either attacks it at once or spends the time $\tau_r$ to
recognize it, then always attacks a prey of type $1$ and attacks a prey of type $2$ with
probability $q_{A2}$.

## Sources

- introduced here, for the energy intake rate $f(q_A, q_{A2})$ of R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, Eq. (12), which is stated there for the reduced decision tree of Figure 6, in which a predator never leaves an encountered prey and always attacks a recognized prey of type $1$, the more profitable type.
