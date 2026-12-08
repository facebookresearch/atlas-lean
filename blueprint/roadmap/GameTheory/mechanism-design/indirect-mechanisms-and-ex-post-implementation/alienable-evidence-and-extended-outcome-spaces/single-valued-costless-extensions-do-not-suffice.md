# Single-valued costless extensions do not suffice

The [characterization by costless extensions](evidence-monotonicity-is-maskin-monotonicity-of-a-costless-extension.md) needs extensions that are correspondences. Let $n = 1$, $\Theta = \{\theta_1, \theta_2, \theta_3\}$, preferences be separable with state-independent outcome preferences in which outcome $a$ is always most preferred, $E_1 = \{x, y\}$ with $E^\ell_1(\theta_1) = \{x\}$, $E^\ell_1(\theta_2) = \{y\}$ and $E^\ell_1(\theta_3) = \{x, y\}$, and $f \equiv a$. Then $f$ is evidence-monotonic, but no single-valued costless extension of $f$ is Maskin-monotonic on the extended outcome space.

## Proof sketch

Any $e^*$ with $e^*(\theta) \in E^\ell_1(\theta)$ verifies evidence monotonicity, since $f$ is constant. A single-valued costless extension must have $\hat f(\theta_1) = (a, x)$ and $\hat f(\theta_2) = (a, y)$. Both maximize the player's utility at $\theta_3$, so no ranking of either falls from $\theta_1$ or $\theta_2$ to $\theta_3$, and Maskin monotonicity would require both in $\hat f(\theta_3)$, which is single-valued.

## Depends on

- [Extended outcome spaces and costless extensions](extended-outcome-spaces-and-costless-extensions.md)
- [Evidence monotonicity](../implementation-with-evidence/evidence-monotonicity.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 4, footnote 20 (p. 339).
