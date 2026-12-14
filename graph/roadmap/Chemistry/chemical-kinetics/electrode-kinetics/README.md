# Electrode kinetics

- [Butler–Volmer equation](butler-volmer-equation.md)
- [Linear response of the Butler–Volmer current and the charge-transfer resistance](butler-volmer-linear-response.md)
- [Tafel asymptotes of the Butler–Volmer current](butler-volmer-tafel-asymptotes.md)
- [The Butler–Volmer current is a smooth increasing bijection](inverse-of-the-butler-volmer-relation.md)
- [Explicit inverse of the symmetric Butler–Volmer relation](symmetric-butler-volmer-inverse.md)
- [Detailed balance and reciprocity of Marcus–Hush–Chidsey rates](marcus-hush-chidsey-detailed-balance.md)
- [The Marcus–Hush–Chidsey rate saturates at large overpotential](marcus-hush-chidsey-rate-saturates.md)
- [Marcus–Hush–Chidsey rate at a metal electrode](marcus-hush-chidsey-rate.md)
- [The error-function profile of a potential step](potential-step-error-function-profile.md)
- [Cottrell equation](cottrell-current.md)
- [Redox hopping in framework films](redox-hopping-in-framework-films/README.md)

## From current to activation overpotential

In a battery or fuel-cell model, prescribing the current rather than the voltage
poses an inverse problem. At fixed surface composition the
[Butler–Volmer equation](butler-volmer-equation.md) gives the oxidation-positive
current density $j$ as a function of the activation overpotential $\eta$. The
[inverse on the whole real line](inverse-of-the-butler-volmer-relation.md) concerns this law
alone. Mass transport, ohmic losses and degradation are outside the model.

Why is there a unique solution even with unequal transfer coefficients? In the
notation of the equation, write $a=\alpha_a n f$ and $c=\alpha_c n f$. Both are
positive. The exponential terms are smooth and the derivative
$j'(\eta)=j_0(a e^{a\eta}+c e^{-c\eta})$ is positive, so the mean value theorem
gives strict increase. On either side of zero the decaying exponential is at
most one. Thus

$$
j(\eta)\ge j_0(e^{a\eta}-1)\quad(\eta\ge0),\qquad
j(\eta)\le j_0(1-e^{-c\eta})\quad(\eta\le0).
$$

The two bounds diverge in opposite directions. Continuity gives every intermediate
current, and comparison with $j(0)=0$ gives the sign of the solution.

With equal coefficients, the [explicit inverse](symmetric-butler-volmer-inverse.md)
undoes the three operations in reverse order: divide the imposed current density
by $2j_0$, take the inverse hyperbolic sine, then divide by $a$. In the notation
of Lecture 13, §3C, the displayed formulas for $\alpha=1/2$ use total current $I$
and exchange current $I_0$. For a common area $A>0$, the densities $j=I/A$ and
$j_0=I_0/A$ give $j/j_0=I/I_0$. With Avogadro constant $N_A$, elementary charge
$e$ and Boltzmann constant $k_B$, the identities $F=N_A e$ and $R=N_A k_B$
give $e/k_B=F/R$.

## Sources

- C. Lim and M. Z. Bazant, [*10.626 Electrochemical Energy Systems*, Lecture 13: Butler-Volmer equation](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/56cfa6e0f28bc8fc1a647cbe679384d1_MIT10_626S14_S11lec13.pdf#page=4), MIT OpenCourseWare (2011 notes, Spring 2014 course), §§2 and 3C, pp. 2 and 4. The general argument above concerns the fixed model, not a claim of the lecture.
- E. R. Cohen et al., [*Quantities, Units and Symbols in Physical Chemistry*](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf#page=86), 3rd ed., IUPAC (2007), §2.13, p. 72, electric current density and notes 22–25; §2.9, p. 45 and the constants table on p. 111 for the molar gas and Faraday constants.
- Earlier attribution for the Butler–Volmer equation: A. J. Bard and L. R. Faulkner, *Electrochemical Methods: Fundamentals and Applications*, 2nd ed., Wiley (2001) (not read; unverified).
