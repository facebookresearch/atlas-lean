# Furchgott's relation for irreversible receptor inactivation

If an irreversible antagonist leaves a fraction $q$ of the receptors and the effect depends only on the stimulus $\propto(\text{active receptors})\times(\text{occupancy})$ through an unchanged increasing function, then agonist concentrations $[\mathrm A]$ before and $[\mathrm A]'$ after that give equal effects satisfy $1/[\mathrm A]=(1/q)(1/[\mathrm A]')+(1-q)/(qK_A)$, whatever that function is.

**Setting.** An agonist binds one class of independent receptor sites with dissociation constant $K_A>0$, so its occupancy at free concentration $[\mathrm A]\ge0$ is $\theta([\mathrm A])=[\mathrm A]/(K_A+[\mathrm A])$ ([single-class binding isotherm](../../biochemistry/protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md)). Before treatment the effect is $E=F\bigl(\varepsilon[R_T]\,\theta([\mathrm A])\bigr)$, where $[R_T]>0$ is the receptor concentration, $\varepsilon>0$ a constant of agonist and tissue (the stimulus per occupied receptor), and $F$ any strictly increasing function. After irreversible inactivation the receptor concentration is $q[R_T]$ with $0<q\le1$, so $q$ is the fraction of receptors left, not the fraction inactivated, while $K_A$, $\varepsilon$ and $F$ are unchanged, so $E'=F\bigl(\varepsilon q[R_T]\,\theta([\mathrm A]')\bigr)$.

**Statement.** Let $[\mathrm A],[\mathrm A]'>0$ be equi-effective, $E([\mathrm A])=E'([\mathrm A]')$. Then $\theta([\mathrm A])=q\,\theta([\mathrm A]')$, and

$$\frac{1}{[\mathrm A]}=\frac{1}{q}\cdot\frac{1}{[\mathrm A]'}+\frac{1-q}{q\,K_A} .$$

So all equi-effective pairs lie on one line in the plane of $(1/[\mathrm A]',1/[\mathrm A])$, with slope $1/q\ge1$ and intercept $(1-q)/(qK_A)\ge0$. If $q<1$, then

$$q=\frac{1}{\text{slope}},\qquad K_A=\frac{\text{slope}-1}{\text{intercept}} .$$

The relation needs no knowledge of $F$: it holds for every shape of concentration–effect curve that arises this way. It rests on the assumptions in the setting: one receptor population, non-cooperative equilibrium binding of the free agonist, an inactivation that removes receptors without changing $K_A$ or the transduction, and equi-effective pairs taken only at effects that the treated tissue still reaches.

## Context

Graduate pharmacology. The method estimates an agonist's dissociation constant from function alone. Here $q$ is the fraction of receptors that a given treatment leaves active; comparing it with the observed loss of maximal effect is what quantifies receptor reserve. The [operational model](operational-model-of-agonism.md) with any transducer slope $n$ is of this form, with $\tau$ falling to $q\tau$, so the relation applies to it whatever $n$ is. With the hyperbolic operational model the inactivated curve has $\alpha'=E_mq\tau/(1+q\tau)$ and $[\mathrm A_{50}]'=K_A/(1+q\tau)$ ([location and asymptote](location-and-asymptote-of-the-operational-model.md)): a tissue with large reserve first shifts its curve to the right with little loss of maximum.

## Depends on

- [Equilibrium occupancy of one class of independent binding sites](../../biochemistry/protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md)

## Proof depends on

- [Equilibrium occupancy of one class of independent binding sites](../../biochemistry/protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md)

## Expansion

$F$ is injective, so equal effects give equal stimuli, $\varepsilon[R_T]\theta([\mathrm A])=\varepsilon q[R_T]\theta([\mathrm A]')$, that is $\theta([\mathrm A])=q\theta([\mathrm A]')$. Since $1/\theta(x)=1+K_A/x$ for $x>0$, this reads $1+K_A/[\mathrm A]=(1/q)(1+K_A/[\mathrm A]')$; subtract $1$ and divide by $K_A$. For the operational model take $\varepsilon=1/K_E$ and $F(S)=E_mS^n/(1+S^n)$ on $S\ge0$, which is strictly increasing.

## Sources

- P. Buchwald, "A receptor model with binding affinity, activation efficacy, and signal amplification parameters for complex fractional response versus occupancy data", *Frontiers in Pharmacology* 10 (2019) 605, <https://doi.org/10.3389/fphar.2019.00605>; read at <https://www.frontiersin.org/journals/pharmacology/articles/10.3389/fphar.2019.00605/full>, Results, "Response after partial irreversible inactivation of the receptor reserve (Furchgott method)": the receptor total reduced to $q[R_{\mathrm{tot}}]$, equi-effective concentrations producing the same stimulus $S=\epsilon_F[LR]$ with hyperbolic binding, the linear relation between reciprocals of equiactive concentrations, slope and intercept giving $q$ and $K_d$, and no assumption on the transduction function beyond its being unchanged; the paper elsewhere calls $q$ the inactivated fraction, but its definition $[R_{\mathrm{tot}}]'=q[R_{\mathrm{tot}}]$ is the one used here. Introduction: receptor reserve and Furchgott's method for quantifying it.
- J. W. Black, P. Leff, N. P. Shankley and J. Wood, "An operational model of pharmacological agonism: the effect of E/[A] curve shape on agonist dissociation constant estimation", *British Journal of Pharmacology* 84(2) (1985) 561–571, <https://doi.org/10.1111/j.1476-5381.1985.tb12941.x>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2947418/>: Introduction and "Model predictions" (Furchgott's method assumes one receptor–transducer system and a simple non-cooperative agonist–receptor interaction; it is valid regardless of the $E/[\mathrm A]$ curve shape under the operational model) and Methods, "Estimation of $K_A$ by Furchgott's method", Eq. (14) and the definitions following it ($K_A$ estimated as $K-M$ from the equi-effective pairs).
- The underlying method is R. F. Furchgott, "The use of β-haloalkylamines in the differentiation of receptors and in the determination of dissociation constants of receptor-agonist complexes", *Advances in Drug Research* 3 (1966) 21–55, cited from the two papers above; it was not read for this page.
