# Demographic projection of location-specific contact matrices

Let the age groups form a finite set. Let $\lambda^H$, $\lambda^W$, $\lambda^S$ and $\lambda^O$ be real matrices indexed by pairs of age groups (location-specific contact rates estimated in reference countries with contact-survey data), and let $P^{\mathrm{ref}}$ and $P$ be the age distributions of the pooled reference population and of the target country: $P^{\mathrm{ref}}_a > 0$, $P_a > 0$ and $\sum_a P^{\mathrm{ref}}_a = \sum_a P_a = 1$. The target's household age matrix is either observed or missing. Finitely many donor countries $d$ have age distributions $P^d$ (positive, summing to $1$) and household age matrices $h^d$. The target and the donors have profiles of socio-demographic indicators, a real-valued distance between profiles is nonnegative between the target and every donor, and the donor weights $\mathrm{weights}_d$, given by a rule applied to these distances, are nonnegative and sum to $1$. The labour-force participation rates $w_a$ and enrolment rates $e_a$ lie in $[0, 1]$, the factor $C$ derived from the pupil–teacher ratio is positive, and $\sum_a P_a e_a > 0$ and $\sum_a P_a w_a > 0$.

A household age matrix $h$ is exact for $P$ when there are $N \ge 1$ individuals, each with an age group and a household, such that $P_a$ is the fraction of individuals in age group $a$ and $h_{a,\alpha}$ is the number of ordered pairs of distinct individuals of the same household with ages $a$ and $\alpha$, divided by the number of individuals of age $a$.

With real division, the projection consists of the following matrices and vectors.

- **Home**. The household age matrix $h$ is the observed one if present, and otherwise $h_{a,\alpha} = P_a \sum_d \mathrm{weights}_d\, h^d_{a,\alpha} / P^d_a$. The population ratio matrix is $\Pi_{a,\alpha} = h_{a,\alpha}/P_a$; without household data it equals $\sum_d \mathrm{weights}_d\, h^d_{a,\alpha} / P^d_a$. The home matrix is $\mu^H_{a,\alpha} = \lambda^H_{a,\alpha}\, h_{a,\alpha}$.
- **Work**. $W_{a,\alpha} = w_a w_\alpha$ and $\mu^W_{a,\alpha} = \lambda^W_{a,\alpha}\, W_{a,\alpha}\, P_\alpha / P^{\mathrm{ref}}_\alpha$.
- **School**. The students of age $a$ are $s_a = P_a e_a$, the number of teachers is $n_t = C \sum_a s_a$, and the teachers of age $a$ are $t_a = P_a\, n_t\, w_a$; then $\sum_a s_a > 0$ and $\sum_a t_a > 0$. With $q_a = s_a / \sum_i s_i + t_a / \sum_i t_i$, the school mixing matrix is $S_{a,\alpha} = q_a q_\alpha$ and $\mu^S_{a,\alpha} = \lambda^S_{a,\alpha}\, (P_\alpha / P^{\mathrm{ref}}_\alpha)\, S_{a,\alpha}$.
- **Other locations**. $\mu^O_{a,\alpha} = \lambda^O_{a,\alpha}\, P_\alpha / P^{\mathrm{ref}}_\alpha$.
- **All locations.** $\mu = \mu^H + \mu^W + \mu^S + \mu^O$.

Moreover:

- $W$ and $S$ are the outer products of $w$ with itself and of $q$ with itself; both are symmetric with rank at most $1$, and the rank is exactly $1$ when $w \ne 0$, respectively $q \ne 0$;
- if $P = P^{\mathrm{ref}}$, then $\mu^O = \lambda^O$;
- if $h$ is exact for $P$, then $P_a h_{a,\alpha} = P_\alpha h_{\alpha,a}$ for all $a$ and $\alpha$, $\sum_\alpha P_\alpha h_{\alpha,a} = P_a \sum_\alpha h_{a,\alpha}$ for every $a$, and if every row sum $\sum_\alpha h_{a,\alpha}$ equals one number $k$, then $\sum_\alpha P_\alpha h_{\alpha,a} = k P_a$ for every $a$.

## Sources

- K. Prem, A. R. Cook, M. Jit, "Projecting social contact matrices in 152 countries using contact surveys and demographic data", PLoS Computational Biology 13(9) (2017) e1005697, Materials and methods, "Extension to the non-POLYMOD countries", "Age-specific contacts in the workplace", "Age-specific contacts in school", "Age-specific contacts at other locations", Eqs. (2)–(9), and "Validation", <https://doi.org/10.1371/journal.pcbi.1005697> (PMC5609774).
