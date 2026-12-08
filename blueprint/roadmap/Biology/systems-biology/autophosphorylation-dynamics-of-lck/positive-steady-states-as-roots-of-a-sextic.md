# Positive steady states as roots of a sextic

This page asks how the positive steady states of the single-site autophosphorylation model can be found when an external kinase is present and Y does not phosphorylate X, by reducing the steady-state equations to one polynomial equation in the concentration of the unphosphorylated form.

A protein has an unphosphorylated form X (concentration $x$) and a phosphorylated form Y ($y$). X phosphorylates itself in trans ($2X \to X + Y$, rate $k_1$), Y phosphorylates X ($X + Y \to 2Y$, rate $k_8$), an external kinase E (concentration $e$) phosphorylates X through a complex XE ($d$), and a phosphatase F (concentration $f$) dephosphorylates Y through a complex YF ($c$). With positive reaction constants the mass-action equations are

$$
\begin{aligned}
\dot x &= -k_1x^2 + k_4 c - k_5 e x + k_6 d - k_8 x y, & \dot d &= k_5 e x - (k_6+k_7)d, & \dot e &= -k_5 e x + (k_6+k_7)d,\\
\dot c &= k_2 f y - (k_3+k_4)c, & \dot f &= -k_2 f y + (k_3+k_4)c, & \dot y &= k_1x^2 - k_2 f y + k_3 c + k_7 d + k_8 x y,
\end{aligned}
$$

with conserved totals $A = x + y + c + d$ of the substrate, $B = c + f$ of phosphatase and $C = d + e$ of kinase. A positive steady state is a steady state at which all six concentrations are positive.

The polynomial $p_6(x) = \sum_{i=0}^6 a_i x^i$ has the coefficients

$$
\begin{aligned}
a_6 &= k_1^2k_2k_5^2,\\
a_5 &= 2k_1^2k_2k_5(k_6+k_7) + k_1k_2k_4k_5^2,\\
a_4 &= k_1k_2\big[-k_5^2\big((A+B)k_4-(k_4+2k_7)C-k_4(k_6+k_7)\big) + k_1(k_6+k_7)^2 + k_1k_5(k_6+k_7)\big] - k_1k_4(k_3+k_4)k_5^2,\\
a_3 &= k_1k_5(k_6+k_7)\big\{k_2\big[-2(A+B)k_4+(k_4+2k_7)C\big] - 2(k_3+k_4)k_4\big\} + k_2k_4\big[k_5^2(Bk_4-k_7C)+k_1(k_6+k_7)^2\big],\\
a_2 &= k_2\big[-k_1k_4(A+B)(k_6+k_7)^2 - k_4^2k_5(k_6+k_7)B + k_5^2\big(k_4A-(k_4+k_7)C-k_4(k_6+k_7)\big)(Bk_4-k_7C)\big]\\
&\quad - (k_3+k_4)k_4\big[k_1(k_6+k_7)^2+k_5^2k_7C\big],\\
a_1 &= k_2k_4k_5(k_6+k_7)\big[B\big(Ak_4-(k_4+k_7)C-k_4(k_6+k_7)\big) + A(k_4B-k_7C)\big] - (k_3+k_4)k_4k_5(k_6+k_7)k_7C,\\
a_0 &= k_2k_4^2(k_6+k_7)^2AB.
\end{aligned}
$$

The number $x_{\max}$ is the largest value of $x$ that satisfies both inequalities

$$
\frac{k_1}{k_4}x^2+\frac{k_5k_7Cx}{k_4(k_5x+k_6+k_7)}\le B, \qquad x+\frac{k_1}{k_4}x^2+\Big(1+\frac{k_7}{k_4}\Big)\frac{k_5Cx}{k_5x+k_6+k_7}\le A.
$$

**Lemma.** For fixed positive totals $A$, $B$ and $C$, with an external kinase present ($C > 0$) but without the $X + Y \to 2Y$ reaction ($k_8 = 0$), positive steady states correspond to roots of a degree-6 polynomial in $(0,x_{\max})$, namely $p_6$.

## Sources

- Lisa Maria Kreusser, Alan D. Rendall, "Autophosphorylation and the dynamics of the activation of Lck", arXiv (2021); Bulletin of Mathematical Biology (2021). Section 4, Lemma 2. <https://doi.org/10.48550/arXiv.2101.09295>. Published version: Bulletin of Mathematical Biology 83(6) (2021), article 64, <https://doi.org/10.1007/s11538-021-00900-9>; the locator refers to the arXiv version.
