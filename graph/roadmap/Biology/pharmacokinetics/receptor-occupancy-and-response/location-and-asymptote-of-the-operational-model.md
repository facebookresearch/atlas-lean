# Location and asymptote of the operational model

In the operational model an agonist's maximal effect is $E_m\tau^n/(1+\tau^n)$, below the system maximum, and its half-maximal concentration is $K_A/\bigl((2+\tau^n)^{1/n}-1\bigr)$. For a hyperbolic transducer the half-maximal concentration is $K_A/(1+\tau)$, below $K_A$ for every positive efficacy.

**Setting.** Let $E([\mathrm A])$ be the [operational model of agonism](operational-model-of-agonism.md) with $K_A,E_m,\tau,n>0$ and $\theta=[\mathrm A]/(K_A+[\mathrm A])$, for free agonist $[\mathrm A]\ge0$.

**Statement.**

1. $E(0)=0$, $E$ is strictly increasing on $[0,\infty)$, and $E([\mathrm A])\to\alpha$ as $[\mathrm A]\to\infty$, where

$$\alpha=E_m\,\frac{\tau^n}{1+\tau^n}<E_m .$$

2. $E([\mathrm A])=\alpha/2$ exactly at the concentration $[\mathrm A_{50}]$ displayed below. As $\tau\to0^+$, $\alpha\to0$ and $[\mathrm A_{50}]\to K_A/(2^{1/n}-1)$, which equals $K_A$ only for $n=1$; for $n=2$ the limit is $K_A/(\sqrt2-1)\approx K_A/0.41$.
3. For $n=1$, $E$ is the [baseline-plus-increment Hill response](../pharmacodynamic-response-models/response.md) with baseline $0$, increment $\alpha$, half-saturation concentration $[\mathrm A_{50}]$ and coefficient $1$, with the values displayed below; in particular $[\mathrm A_{50}]<K_A$ for every $\tau>0$.

$$[\mathrm A_{50}]=\frac{K_A}{(2+\tau^n)^{1/n}-1}$$

$$n=1:\qquad E([\mathrm A])=\frac{\alpha\,[\mathrm A]}{[\mathrm A_{50}]+[\mathrm A]},\qquad \alpha=E_m\frac{\tau}{1+\tau},\qquad [\mathrm A_{50}]=\frac{K_A}{1+\tau}$$

So a large $\tau$ gives a full agonist ($\alpha\approx E_m$) whose half-maximal concentration lies far below its dissociation constant and which occupies a small fraction of receptors at half-maximal effect; a small $\tau$ gives a partial agonist whose $[\mathrm A_{50}]$ is near $K_A/(2^{1/n}-1)$, so that extrapolating half-maximal concentrations toward small $\tau$ estimates $K_A$ only when $n=1$. Because $\tau$ depends on the tissue, the same agonist can be full in one tissue and partial in another, and a fitted half-maximal concentration measures neither affinity nor efficacy alone. In the model, receptor reserve is this gap between occupancy and effect; it is governed by $\tau$ and so depends on agonist and tissue together.

## Context

Graduate pharmacology. The source's example with $n=1$ and $\tau=10$ has $\alpha=0.91E_m$ and $[\mathrm A_{50}]=0.09K_A$. Methods that change the receptor population, such as [irreversible receptor inactivation](furchgott-relation-for-irreversible-receptor-inactivation.md), compare concentration–effect curves to estimate $K_A$.

## Depends on

- [Operational model of agonism](operational-model-of-agonism.md)
- [Baseline-plus-increment Hill response](../pharmacodynamic-response-models/response.md)

## Proof depends on

- [Operational model of agonism](operational-model-of-agonism.md)
- [Baseline-plus-increment Hill response](../pharmacodynamic-response-models/response.md)
- [Equilibrium occupancy of one class of independent binding sites](../../biochemistry/protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md)

## Expansion

Item 1: $\theta$ is strictly increasing from $0$ toward $1$, and $u\mapsto E_mu^n/(1+u^n)$ is strictly increasing on $[0,\infty)$, so $E$ is strictly increasing with limit $E_m\tau^n/(1+\tau^n)$. Item 2: with $u=(\tau\theta)^n$, $u/(1+u)=\tau^n/(2(1+\tau^n))$ gives $u=\tau^n/(2+\tau^n)$, so $\theta^n=1/(2+\tau^n)$, and $[\mathrm A]=K_A\theta/(1-\theta)=K_A/(\theta^{-1}-1)$. The limit as $\tau\to0^+$ is continuity at $\tau=0$, and $2^{1/n}-1=1$ only for $n=1$. Item 3: for $n=1$, $E=E_m\tau[\mathrm A]/(K_A+(1+\tau)[\mathrm A])$; divide numerator and denominator by $1+\tau$.

## Sources

- J. W. Black, P. Leff, N. P. Shankley and J. Wood, "An operational model of pharmacological agonism: the effect of E/[A] curve shape on agonist dissociation constant estimation", *British Journal of Pharmacology* 84(2) (1985) 561–571, <https://doi.org/10.1111/j.1476-5381.1985.tb12941.x>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2947418/>: Eqs. (5)–(6) and the text after them (asymptote $\alpha$ and location $[\mathrm A_{50}]$; large $\tau$: $\alpha\approx E_m$ and $[\mathrm A_{50}]\ll K_A$, full agonism; small $\tau$: partial agonism, $[\mathrm A_{50}]\approx K_A$); Eqs. (9)–(10) for general $n$ and the statement that as $\tau$ is reduced $[\mathrm A_{50}]$ approaches $K_A/(2^{1/n}-1)$, equal to $K_A$ only for $n=1$ and $K_A/0.41$ for $n=2$; the figure legend with $n=1$, $[R_0]/K_E=10$, $\alpha=0.91E_m$ and $[\mathrm A_{50}]=0.09K_A$; equations rendered as images and checked against these values.
- P. Buchwald, "A receptor model with binding affinity, activation efficacy, and signal amplification parameters for complex fractional response versus occupancy data", *Frontiers in Pharmacology* 10 (2019) 605, <https://doi.org/10.3389/fphar.2019.00605>; read at <https://www.frontiersin.org/journals/pharmacology/articles/10.3389/fphar.2019.00605/full>, Introduction (receptor reserve: near-maximal response at partial occupancy).
