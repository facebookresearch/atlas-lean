# Poisson random-effects model of age- and location-specific contact rates

In a contact survey, let $X^{L}_{i,\alpha}$ be the number of contacts that participant $i$, of age group $a_i$, reports at location $L \in \{\text{home}, \text{work}, \text{school}, \text{other}\}$ with individuals of age group $\alpha$. The model is

$$X^{L}_{i,\alpha} \sim \mathrm{Poisson}\bigl(\mu^{L}_{i,\alpha}\bigr),$$

$$\mu^{\text{home}}_{i,\alpha} = \sigma_i \, \lambda^{\text{home}}_{a_i, \alpha} \, (\nu_{i,\alpha} + \delta_H), \qquad \mu^{\text{work}}_{i,\alpha} = \sigma_i \, \lambda^{\text{work}}_{a_i, \alpha} \, w_i, \qquad \mu^{\text{school}}_{i,\alpha} = \sigma_i \, \lambda^{\text{school}}_{a_i, \alpha} \, s_i, \qquad \mu^{\text{other}}_{i,\alpha} = \sigma_i \, \lambda^{\text{other}}_{a_i, \alpha},$$

independently given the parameters, where $\sigma_i > 0$ is a participant-level random effect for overall social activity, shared across that participant's locations; $\nu_{i,\alpha} \in \{0, 1, 2, \dots\}$ is the number of cohabitants of $i$ in age group $\alpha$; $w_i, s_i \in \{0, 1\}$ indicate whether $i$ went to work and to school on the survey day; $\delta_H \ge 0$ is a background parameter for contacts with visitors at home; and $\lambda^{L}_{a,\alpha} > 0$ is the typical daily contact rate between age groups $a$ and $\alpha$ at location $L$, the key estimand. For each location, the prior sets $\log\lambda^L_{a,\alpha}$ to the arithmetic mean of the hyperparameters $\epsilon^L_{A,A'}$ over the cell $(a,\alpha)$ and its up to four adjacent cells. Each hyperparameter has a normal prior with mean $0$ and standard deviation $100$ (S1 Text, Section A.8, Figures B and C).

The rates $\lambda^{L}$ are not themselves the contact matrices. For a country $c$, the projected contact matrices are

$$\mu^{\text{home},c}_{a,\alpha} = \lambda^{\text{home}}_{a,\alpha} \, (h^{c}_{a,\alpha} + \delta_H), \qquad \mu^{\text{work},c}_{a,\alpha} = \lambda^{\text{work}}_{a,\alpha} \, \frac{w^{c}_{a}}{w^{\mathrm{P}}_{a}} \, p^{\text{work}}, \qquad \mu^{\text{school},c}_{a,\alpha} = \lambda^{\text{school}}_{a,\alpha} \, \frac{S^{c}_{a}}{S^{\mathrm{P}}_{a}} \, p^{\text{school}}, \qquad \mu^{\text{other},c}_{a,\alpha} = \lambda^{\text{other}}_{a,\alpha} \, \frac{P^{c}_{\alpha}}{P^{\mathrm{P}}_{\alpha}}.$$

Here $h^c_{a,\alpha}$ is the projected mean number of age-$\alpha$ household members for a person in age group $a$. The quantities $w^c_a$, $S^c_a$ and $P^c_\alpha$ are the labour-force participation rate at age $a$, the ratio of students and teachers of age $a$ to the population of that age, and the share of the total population in age group $\alpha$, respectively. The rates $\lambda^L$ are fitted separately for each POLYMOD country (Materials and methods, "Updating country-specific demography and setting parameters"), and superscript $\mathrm{P}$ denotes the corresponding quantities of that survey population. The probabilities $p^{\text{work}}$ and $p^{\text{school}}$ are the proportions attending work among survey respondents and attending school among respondents of school-going age, respectively (S1 Text, Sections A.2.2–A.5). The location-specific matrices $C^{L,c} = (\mu^{L,c}_{a,\alpha})$ are combined into the all-locations matrix

$$C^{c} = C^{\text{home},c} + C^{\text{work},c} + C^{\text{school},c} + C^{\text{other},c}.$$

In the physical-distancing scenarios of Prem et al. (2021, Materials and methods, "Impact on modelling of interventions"), transmission outside the household is reduced by a fraction $r$, with $r = 0.2$ or $r = 0.5$, in addition to a 50% reduction in transmission from clinical cases through self-isolation. The force of infection in S1 Text, Section A.7 is linear in the contact matrix, so the distancing reduction is the same as replacing $C^{c}$ by $C^{\text{home},c} + (1-r)(C^{\text{work},c} + C^{\text{school},c} + C^{\text{other},c})$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

Without the random effect, repeated reports by the same participant at several locations would be treated as independent and over-dispersion across individuals would be absorbed into the age rates; the multiplicative $\sigma_i$ turns the Poisson into a Poisson mixture whose marginal variance exceeds its mean, while leaving $\lambda$ interpretable as the rate for an average participant. Because $R_0$ is the spectral radius of a matrix that scales linearly with $C$, a uniform reduction of all contacts by a fraction $r$ scales $R_0$ by $1 - r$, but a reduction confined to non-household settings reduces $R_0$ by less, by an amount that depends on how much of the dominant eigenvector's mass sits in household contacts. Comparison of the updated synthetic matrices with empirical matrices from eleven settings gave a median correlation of 0.84 (interquartile range 0.76–0.88), and the basic reproduction number computed from urban matrices exceeded that from rural matrices.

## Sources

- Prem K, van Zandvoort K, Klepac P, Eggo RM, Davies NG, et al. Projecting contact matrices in 177 geographical regions: an update and comparison with empirical data for the COVID-19 era. *PLoS Computational Biology* 17(7) (2021) e1009098, Materials and methods, "Updating country-specific demography and setting parameters" and "Impact on modelling of interventions", and S1 Text, Sections A.2.2–A.5, A.7 and A.8. DOI <https://doi.org/10.1371/journal.pcbi.1009098>. PMCID PMC8354454.
