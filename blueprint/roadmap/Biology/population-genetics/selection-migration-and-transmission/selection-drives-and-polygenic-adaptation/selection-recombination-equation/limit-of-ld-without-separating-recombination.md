# Limit of LD without separating recombination

This page concerns the long-time linkage disequilibrium between two neutral sites hitchhiking with a selected site when no crossover separates the two neutral sites from each other, in the deterministic selection–recombination equation on three sites.

**Setting.** Consider the deterministic selection–recombination equation on three sites $S=\{i_\bullet,L,R\}=\{1,2,3\}$. Each site carries allele $0$ or $1$. The type distribution at time $t$ on $X=\{0,1\}^S$ is $\omega_t$, and for $A\subseteq S$, $\omega_{A,t}$ is its marginal on the sites in $A$. Site $i_\bullet$ carries a beneficial allele (allele $0$) with selective advantage $s>0$, and $L<R$ are linked neutral sites. Single crossovers occur at rates $\varrho_i\ge0$, $i\in S^\circ=S\setminus\{i_\bullet\}$. A crossover at site $i$ separates the tail $D_i=\{j\in S: i_\bullet\le i\le j\text{ or }i_\bullet\ge i\ge j\}$ from the head $C_i=S\setminus D_i$, which contains $i_\bullet$. With $f(\nu)=\nu_{\{i_\bullet\}}(0)$ the proportion of fit individuals in $\nu$, $F(\nu)(x)=(1-x_{i_\bullet})\,\nu(x)$, and $\omega_{C_i,t}\otimes\omega_{D_i,t}$ the product of the marginals on $C_i$ and $D_i$, the equation reads

$$\dot\omega_t=s\bigl(F(\omega_t)-f(\omega_t)\,\omega_t\bigr)+\sum_{i\in S^\circ}\varrho_i\bigl(\omega_{C_i,t}\otimes\omega_{D_i,t}-\omega_t\bigr).$$

Split the total crossover rate into

- $\varrho_{\rm s}$, the rate of crossovers that separate $L$ from $R$ (the sum of the $\varrho_i$ over those $i\in S^\circ$ for which $C_i$ and $D_i$ each contain exactly one of $L$ and $R$), and
- $\varrho_{\rm ns}=\sum_{i\in S^\circ}\varrho_i-\varrho_{\rm s}$, the rate of crossovers that separate the intact block $\{L,R\}$ from $i_\bullet$.

If the selected site lies between the neutral ones ($i_\bullet=2$), then $\varrho_{\rm ns}=0$. The linkage disequilibrium between the neutral sites of a distribution $\nu$ on $X$ is

$$\mathrm{Cor}(\nu)=\nu_{\{L,R\}}\bigl((1,1)\bigr)-\nu_{\{L\}}(1)\,\nu_{\{R\}}(1).$$

Let $\omega^{\rm ns}$ be the solution, with the same initial condition $\omega_0$, of the equation with $\varrho_{\rm s}$ set to $0$, and $\omega^{\rm ns}_\infty=\lim_{t\to\infty}\omega^{\rm ns}_t$. Let $\omega^{(0)}$ be the solution under selection alone, $\dot\omega^{(0)}_t=s\bigl(F(\omega^{(0)}_t)-f(\omega^{(0)}_t)\,\omega^{(0)}_t\bigr)$ with $\omega^{(0)}_0=\omega_0$, and $\omega^{(0)}_{A,\tau}$ its marginal on $A$ at time $\tau$. The beneficial type exists initially on a single background when $\omega_0$ gives positive weight to exactly one type $x$ with $x_{i_\bullet}=0$.

**Lemma.** (Limit without separating recombination.) If the beneficial type initially exists on a single background, so that $\omega^{(0)}_t$ converges to a point mass, then for $\varrho_{\rm ns}=0$ one has $\mathrm{Cor}(\omega^{\rm ns}_\infty)=0$. For $\varrho_{\rm ns}>0$,

$$\mathrm{Cor}(\omega^{\rm ns}_\infty)=\int_0^\infty\varrho_{\rm ns}e^{-\varrho_{\rm ns}\tau}\,\omega^{(0)}_{\{L,R\},\tau}\bigl((1,1)\bigr)\,d\tau-\Bigl(\int_0^\infty\varrho_{\rm ns}e^{-\varrho_{\rm ns}\tau}\,\omega^{(0)}_{\{L\},\tau}(1)\,d\tau\Bigr)\Bigl(\int_0^\infty\varrho_{\rm ns}e^{-\varrho_{\rm ns}\sigma}\,\omega^{(0)}_{\{R\},\sigma}(1)\,d\sigma\Bigr).$$

## Depends on

- [Ancestral initiation graph solution of the selection–recombination equation](ancestral-initiation-graph-solution-of-the-selection-recombination-equation.md)

## Proof depends on

- [Ancestral initiation graph solution of the selection–recombination equation](ancestral-initiation-graph-solution-of-the-selection-recombination-equation.md)

## Expansion

In the ancestral initiation graph, the line ancestral to $\{L,R\}$ hitchhikes with the selected site for an $\mathrm{Exp}(\varrho_{\rm ns})$ time and then detaches. Its type is therefore sampled from the pure-selection solution at that random time, which gives the integral formula. Because disequilibrium is a second-order quantity, the single-ancestry heuristic $\mathrm{Cor}(\omega^{(0)}_{1/\varrho_{\rm ns}})$ only approximates this limit.

## Sources

- Frederic Alberti, Carolin Herrmann, Ellen Baake, "Selection, recombination, and the ancestral initiation graph", *Theoretical Population Biology* 142 (2021), 46–56, <https://doi.org/10.1016/j.tpb.2021.08.001>; preprint arXiv:2101.10080 (2021), Section 4, Lemma 4.1, <https://doi.org/10.48550/arXiv.2101.10080>.
