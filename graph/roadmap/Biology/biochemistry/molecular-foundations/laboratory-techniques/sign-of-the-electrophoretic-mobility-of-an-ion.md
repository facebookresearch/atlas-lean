# Sign of the electrophoretic mobility of an ion

In the dilute-solution Nernst–Planck model an ion of charge $ze$ has electrophoretic mobility $zeD/(k_BT)$, where $D>0$ is its diffusivity: the mobility has the sign of the charge, so cations drift toward the negative electrode, anions toward the positive electrode, and an uncharged species does not drift in the field.

**Setting.** Consider an ionic species in a dilute electrolyte (activity equal to concentration) at absolute temperature $T>0$, with charge $ze$, where $z$ is an integer (the valence, possibly $0$) and $e>0$ the elementary charge, and with tracer diffusivity $D>0$. Write $k_B$ for Boltzmann's constant. In the [Nernst–Planck model](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-planck-flux.md) the species' flux is the sum of a diffusion term and an electromigration (drift) term in the field $\mathbf E=-\nabla\varphi$; its mobility $M$, the drift velocity per unit force, is related to $D$ by the [Einstein relation](../../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/electrostatics-plane-waves-and-fresnel-coefficie/diffusion-coeff.md)

$$D=M\,k_BT ,$$

and the force the field exerts on one ion is $ze\,\mathbf E$.

**Statement.** In this model the drift velocity of the species is $zeM\,\mathbf E$, so its [electrophoretic mobility](electrophoretic-mobility.md) is

$$\mu=zeM=\frac{zeD}{k_BT}.$$

Since $M=D/(k_BT)>0$, $\mu$ has the sign of $z$: a cation ($z>0$) drifts along $\mathbf E$, toward the negative electrode; an anion ($z<0$) drifts against $\mathbf E$, toward the positive electrode; and for $z=0$ the electromigration term vanishes, $\mu=0$. Writing $f=1/M$ for the friction coefficient (force per unit drift velocity, this page's notation), $\mu=ze/f$.

The statement is about this model of a dilute solution, with activity coefficients equal to one. It does not cover a colloidal particle whose charge is screened by a diffuse double layer. The statement fixes the charge $ze$; a molecule whose protonation state fluctuates has a mean charge, which this page does not treat.

## Context

Undergraduate physical chemistry and biochemistry. For an amino acid or a protein the relevant charge at the buffer pH is its mean charge, which vanishes at the [isoelectric point](../amino-acid-acid-base-chemistry/isoelectric-point.md); the sign rule of this page is the model behind separation by charge in electrophoresis.

## Remarks

The source's claims beyond the statement above. Kozlowski states that in gel electrophoresis the direction of protein migration depends on the charge: proteins migrate toward the anode when the buffer pH exceeds their isoelectric point, toward the cathode when it is below, and stop migrating when the two are equal (Methods, first subsection). The lecture notes on electrokinetics state that a suspended charged particle and the ions of its diffuse double layer are neutral overall and feel no net electrostatic body force, and that the particle moves by the slip of the double layer at a velocity proportional to the field (Lecture 29, Section 3.4).

## Depends on

- [Electrophoretic mobility](electrophoretic-mobility.md)
- [One-dimensional Nernst–Planck flux](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-planck-flux.md)
- [Einstein diffusion coefficient](../../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/electrostatics-plane-waves-and-fresnel-coefficie/diffusion-coeff.md)

## Proof depends on

None.

## Expansion

A settling source (refereed work, a published textbook, or instructor-authored dated course notes) stating, at an exact locator, that in a dilute electrolyte an ion of charge $ze$ and diffusivity $D$ drifts with velocity $(zeD/k_BT)\,\mathbf E$ in a field $\mathbf E$.

## Sources

- MIT Student (and M. Z. Bazant), 10.626 Electrochemical Energy Systems, Lecture 22 "Transport in Bulk Electrolytes", lecture notes (2011), MIT OpenCourseWare, Spring 2014, <https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec22.pdf>: Section 1, Eqs. (1)–(6) (flux from mobility times concentration times the gradient of the electrochemical potential, the Einstein relation between mobility and diffusivity, the electrochemical potential with the term $z_ie\varphi$, and the dilute Nernst–Planck flux as diffusion plus electromigration), and Section 5, text after Eq. (29) (the field mobility $z_ieM_i=z_ieD_i/k_BT$ as the drift velocity per electric field, $M_i$ being the velocity per electrostatic force $z_ie\mathbf E$).
- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods, first subsection (direction of protein migration relative to the isoelectric point; its parenthetical calls the anode the negative electrode; the Remarks do not follow it).
- MIT Student (and M. Z. Bazant), 10.626 Electrochemical Energy Systems, Lecture 29 "Electrokinetics", lecture notes (2011), MIT OpenCourseWare, Spring 2014, <https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/15764954cae77f507994e0b948dce6d9_MIT10_626S14_S11lec29.pdf>: Section 3.4 "Electrophoresis" (a suspended charged particle with its double layer is neutral overall, feels no net electrostatic body force, and moves by the slip of the double layer).
