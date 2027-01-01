# Observed graft-survival fraction at a fixed horizon

**Definition (mathematical restatement of the count in Fisher et al., 2020, Figure 1A and its caption).** Let $N\in\mathbb{Z}_{\ge 1}$ be the number of animals in an arm and let $t\in[0,\infty)$ be the horizon in days after transplantation. For each $i\in\{1,\ldots,N\}$, let $T_i\in[0,\infty]$ be the graft-failure time and $C_i\in[0,\infty]$ the follow-up cutoff, both measured from transplantation. Use $+\infty$ for a graft that never fails or for the absence of a follow-up cutoff, respectively. The observed time is $Y_i=\min(T_i,C_i)$, so $Y_i>t$ exactly when both $T_i>t$ and $C_i>t$. Define the count $n_t$ and the observed graft-survival fraction $p_{\mathrm{obs}}(t)$ by

$$
n_t=|\{i\in\{1,\ldots,N\}:Y_i>t\}|=\sum_{i=1}^N\mathbf{1}_{\{Y_i>t\}},\qquad p_{\mathrm{obs}}(t)=\frac{n_t}{N}.
$$

The indicator $\mathbf{1}_{\{Y_i>t\}}$ is $1$ if $Y_i>t$ and $0$ otherwise.

## Context

Fisher et al. report six of eight grafts surviving beyond day 200 in the middle loading arm, so the observed fraction there is $6/8=75\%$. The denominator is the whole arm. An animal whose follow-up does not establish survival beyond the horizon does not enter the numerator, but that absence does not establish graft failure. This fraction is a count at one time, not the mean survival time reported for the other loading arms.

## Depends on

None.

## Sources

- J. D. Fisher et al., “In situ recruitment of regulatory T cells promotes donor-specific tolerance in vascularized composite allotransplantation,” *Science Advances* 6(11):eaax8429 (2020), DOI 10.1126/sciadv.aax8429. Results, “Recruitment-MP prevents rejection and promotes long-term survival of hindlimb allografts” (six of eight beyond day 200 and mean survival times for the other loading arms); Figure 1A caption (follow-up threshold and count). https://pmc.ncbi.nlm.nih.gov/articles/PMC7069700/
