# Separating crossovers damp LD exponentially

This page concerns how crossovers that separate two linked neutral sites from each other change the linkage disequilibrium between them while a beneficial allele at a third, selected site sweeps, in the deterministic selection–recombination equation on three sites.

**Setting.** Consider the deterministic selection–recombination equation on three sites $S=\{i_\bullet,L,R\}=\{1,2,3\}$. Each site carries allele $0$ or $1$. The type distribution at time $t$ on $X=\{0,1\}^S$ is $\omega_t$, and for $A\subseteq S$, $\omega_{A,t}$ is its marginal on the sites in $A$. Site $i_\bullet$ carries a beneficial allele (allele $0$) with selective advantage $s>0$, and $L<R$ are linked neutral sites. Single crossovers occur at rates $\varrho_i\ge0$, $i\in S^\circ=S\setminus\{i_\bullet\}$. A crossover at site $i$ separates the tail $D_i=\{j\in S: i_\bullet\le i\le j\text{ or }i_\bullet\ge i\ge j\}$ from the head $C_i=S\setminus D_i$, which contains $i_\bullet$. With $f(\nu)=\nu_{\{i_\bullet\}}(0)$ the proportion of fit individuals in $\nu$, $F(\nu)(x)=(1-x_{i_\bullet})\,\nu(x)$, and $\omega_{C_i,t}\otimes\omega_{D_i,t}$ the product of the marginals on $C_i$ and $D_i$, the equation reads

$$\dot\omega_t=s\bigl(F(\omega_t)-f(\omega_t)\,\omega_t\bigr)+\sum_{i\in S^\circ}\varrho_i\bigl(\omega_{C_i,t}\otimes\omega_{D_i,t}-\omega_t\bigr).$$

Let $\varrho_{\rm s}$ be the rate of crossovers that separate $L$ from $R$, that is, the sum of the $\varrho_i$ over those $i\in S^\circ$ for which $C_i$ and $D_i$ each contain exactly one of $L$ and $R$. The linkage disequilibrium between the neutral sites is

$$\mathrm{Cor}(\omega_t)=\omega_{\{L,R\},t}\bigl((1,1)\bigr)-\omega_{\{L\},t}(1)\,\omega_{\{R\},t}(1).$$

Let $\omega^{\rm ns}$ be the solution, with the same initial condition $\omega_0$, of the equation with $\varrho_{\rm s}$ set to $0$, that is, with every $\varrho_i$ that contributes to $\varrho_{\rm s}$ set to $0$.

**Proposition.** (Separating recombination acts multiplicatively.) For all $t\ge0$,

$$\mathrm{Cor}(\omega_t)=e^{-\varrho_{\rm s}t}\,\mathrm{Cor}(\omega^{\rm ns}_t).$$

## Depends on

- [Ancestral initiation graph solution of the selection–recombination equation](ancestral-initiation-graph-solution-of-the-selection-recombination-equation.md)

## Proof depends on

- [Ancestral initiation graph solution of the selection–recombination equation](ancestral-initiation-graph-solution-of-the-selection-recombination-equation.md)

## Expansion

In the ancestral initiation graph the line ancestral to $\{L,R\}$ is hit at rate $\varrho_{\rm s}$ by splittings that separate $L$ from $R$. With probability $e^{-\varrho_{\rm s}t}$ no such splitting occurs, and the delivered pair has the law $\omega^{\rm ns}_t$. Otherwise the two alleles come from independent leaves and contribute no correlation.

## Sources

- Frederic Alberti, Carolin Herrmann, Ellen Baake, "Selection, recombination, and the ancestral initiation graph", *Theoretical Population Biology* 142 (2021), 46–56, <https://doi.org/10.1016/j.tpb.2021.08.001>; preprint arXiv:2101.10080 (2021), Section 4, Proposition 4.2, <https://doi.org/10.48550/arXiv.2101.10080>.
