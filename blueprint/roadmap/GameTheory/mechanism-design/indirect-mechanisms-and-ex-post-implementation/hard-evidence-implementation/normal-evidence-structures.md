# Normal evidence structures

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. The evidence structure is *normal* if for all $i$ and $\theta$ there is $\bar e_i(\theta) \in E^\ell_i(\theta)$ such that $\bar e_i(\theta) \in E^\ell_i(\theta')$ implies $E^\ell_i(\theta) \subseteq E^\ell_i(\theta')$: a summary piece of evidence proves everything the player could prove at $\theta$. For example, $E^\ell_i(\theta) = [0, \theta_i]$ is normal with $\bar e_i(\theta) = \theta_i$, and the nested range condition of Green and Laffont (with $E_i = \Theta$ and $\theta \in E^\ell_i(\theta)$) implies normality with $\bar e_i(\theta) = \theta$, but not conversely: with $E^\ell_i(\theta_1) = \{\theta_1, \theta_2\}$ and $E^\ell_i(\theta_2) = E^\ell_i(\theta_3) = \{\theta_2, \theta_3\}$, normality holds with $\bar e_i(\theta_1) = \theta_1$, $\bar e_i(\theta_2) = \bar e_i(\theta_3) = \theta_3$, while the nested range condition fails.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, Definition 9 and footnote 31 (p. 347).
