# Inverse of the Butler–Volmer relation

For equal transfer coefficients $\alpha_a=\alpha_c=1/2$ the Butler–Volmer relation is inverted by $\eta=\frac{2RT}{nF}\operatorname{arsinh}\frac{j}{2j_0}$. This page also covers, as mandatory scope stated in its expansion, the general fixed-model result: for any fixed positive coefficients the current is a smooth strictly increasing bijection of $\mathbb R$ with $j(0)=0$.

Let $j(\eta)=j_0\big(e^{\alpha_anf\eta}-e^{-\alpha_cnf\eta}\big)$ be the [Butler–Volmer current density](butler-volmer-equation.md)
with fixed $j_0>0$, $n\ge1$, $T>0$ and $f=F/(RT)$, and take $\alpha_a=\alpha_c=1/2$. Then

$$j(\eta)=2j_0\sinh\!\Big(\frac{nF\eta}{2RT}\Big),$$

and the relation is inverted, for every real current density $\bar j$, by

$$\eta(\bar j)=\frac{2RT}{nF}\operatorname{arsinh}\!\Big(\frac{\bar j}{2j_0}\Big).$$

Lecture 13, Sec. 3C, prints this case with the total anodic current $I$ and exchange current $I_0$:
$I=2I_0\sinh(ne\eta/2k_BT)$ and $\eta=\frac{2k_BT}{ne}\sinh^{-1}\frac{I}{2I_0}$. For the same positive electrode area $A$,
$j=I/A$ and $j_0=I_0/A$, so $I/I_0=j/j_0$, and $e/k_B=F/R$.

Scope. This page also covers the general fixed-model statement given in the expansion, for independent positive
coefficients $\alpha_a$, $\alpha_c$ with neither equality nor complementarity assumed: the current is infinitely
differentiable, strictly increasing and bijective, with $j(0)=0$, both infinite tails, and exactly one activation
overpotential of the same sign for every current density. That statement is a mandatory part of this page: a result
for $\alpha_a=\alpha_c=1/2$ alone, or for equal coefficients alone, does not complete it. It is a mathematical
consequence of the stipulated constitutive function, not a theorem printed by the cited sources and not a claim that an
experimental electrode realizes every current. Coupling the activation overpotential to mass transport, ohmic losses and
degradation is outside this node and belongs in separate nodes.

## Context

Undergraduate electrochemistry. Inverting Butler–Volmer is how battery and fuel-cell models turn an imposed current into an activation voltage loss; the symmetric case $\alpha=1/2$ is the common default. The slope of $j$ at $\eta=0$ is on the [linear-response page](butler-volmer-linear-response.md), and the behaviour at large overpotential on the [Tafel asymptotes page](butler-volmer-tafel-asymptotes.md).

## Sources

- M. Z. Bazant, Theory of chemical kinetics and charge transfer based on nonequilibrium thermodynamics, *Accounts of Chemical Research* 46 (2013), 1144–1160; numbers from arXiv:1208.1587v5, PDF p. 5, section “Generalized Butler–Volmer Kinetics”, Eq. (27) in that version (the Butler–Volmer law with transfer coefficients $\alpha_a$, $\alpha_c$, written for the net reduction current per active site; the passage states the law, not the bijection). [arXiv:1208.1587v5](https://arxiv.org/abs/1208.1587v5); [doi:10.1021/ar300145c](https://doi.org/10.1021/ar300145c)
- E. R. Cohen, T. Cvitaš, J. G. Frey, B. Holmström, K. Kuchitsu, R. Marquardt, I. Mills, F. Pavese, M. Quack, J. Stohner, H. L. Strauss, M. Takami and A. J. Thor, *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book), 3rd edition, RSC Publishing, 2007, Section 2.13, p. 72 (overpotential, exchange current density and transfer coefficients, notes 23–25). [doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889); [IUPAC PDF](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf)
- M. Z. Bazant, *10.626 Electrochemical Energy Systems*, lecture notes (2011; the S11 notes hosted with the MIT OpenCourseWare Spring 2014 course), Lecture 13: Butler-Volmer equation, Sec. 3C, PDF p. 4 (symmetric electron transfer, $\alpha=1/2$: $I=2I_0\sinh(ne\eta/2k_BT)$, inverted as $\eta=\frac{2k_BT}{ne}\sinh^{-1}\frac{I}{2I_0}$). [Lecture PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec13.pdf); [course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/)
- Original attribution, retained from the expanded node and not rechecked here: A. J. Bard and L. R. Faulkner, *Electrochemical Methods: Fundamentals and Applications*, 2nd edition, Wiley, 2001, for the Butler–Volmer equation. The opened sources above supply the constitutive law and the $\alpha=1/2$ inverse used here.
