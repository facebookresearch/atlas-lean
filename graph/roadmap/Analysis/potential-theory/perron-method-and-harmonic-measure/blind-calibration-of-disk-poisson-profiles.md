# Blind calibration of disk Poisson profiles

On one labeled sensor circle observe a finite family of positive continuous functions $H_j(s)$, one for each labeled pole. As a **model hypothesis**, suppose

$$H_j(s)=a_j G(s)P(z_j,\beta(s)),\qquad P(z,\xi)=\frac{1-|z|^2}{|\xi-z|^2}.$$

Here $z_j$ lies in the open unit disk, $a_j>0$ is an unknown strength, $G>0$ is an unknown continuous gain shared by all channels, and $\beta$ is an unknown homeomorphism from the sensor circle onto the unit circle, of either orientation. Values with the same sensor label are paired across all channels. These are pointwise profiles, not known densities in a measured arclength coordinate. No derivative of $\beta$ or normalization of $G$ is assumed.

Let $M_{ij},m_{ij}$ be the maximum and minimum of $\log(H_j/H_i)$. Their midpoint is $\log(a_j/a_i)$ and their half-difference is the hyperbolic distance $d(z_i,z_j)$, with $d(0,r)=2\operatorname{artanh}r$. If two poles are distinct, the complete family determines **every** pole, all strengths, $G$ and $\beta$ up to a common disk isometry (allowing reflection) and a common strength scale. If all poles coincide, the relative strengths remain determined but the registration $\beta$ is arbitrary.

After sending two distinct labeled poles to $0$ and $r>0$, choosing increasing boundary orientation and fixing the first strength to one, the angular registration is conditionally $1/2$-Hölder in the uniform log-profile error. The exponent is sharp for two poles. A third pole a definite distance off the diameter in these normalized coordinates improves the estimate to Lipschitz. These are comparisons of admissible profiles and do not assume a derivative bound on the sensor homeomorphism.

## Depends on

- [Harmonic measure](is-harmonic-measure.md): $P(z,\xi)$ is the unit disk harmonic-measure density against normalized angular measure at the boundary. It multiplies the reference gain in the model above. In particular $P(0,\xi)=1$ at every sensor label.

## Proof depends on

- [Schwarz–Pick lemma](../../complex-analysis/geometric-function-theory/schwarz-pick-lemma/schwarz-pick.md): applying the Schwarz–Pick bound to a holomorphic disk automorphism and its inverse gives invariance of $d(z,w)=2\operatorname{artanh}|(w-z)/(1-\bar z w)|$. Conjugation also preserves $d$. For the automorphism $T(z)=(z-b)/(1-\bar b z)$, substitution in the Poisson kernel gives

$$P(Tz,T\xi)=P(z,\xi)/J_T(\xi),\qquad J_T(\xi)=(1-|b|^2)/|1-\bar b\xi|^2.$$

Indeed $1-|Tz|^2=(1-|b|^2)(1-|z|^2)/|1-\bar b z|^2$ and $|T\xi-Tz|=(1-|b|^2)|\xi-z|/(|1-\bar b\xi|\,|1-\bar b z|)$. Rotations and conjugation have $J=1$, and the factors multiply under composition. Thus applying a common such map $T$ to all poles and to $\beta$ preserves the readings if $G$ is multiplied by $J_T\circ\beta$. Multiplying every strength by the same $k>0$ and dividing the gain by $k$ is also invisible.

In any ratio the gain and the covariance factors cancel. Send pole $i$ to zero and rotate pole $j$ to $r=\tanh(d(z_i,z_j)/2)\ge0$. The remaining Poisson ratio is $P(r,e^{it})=(1-r^2)/(1+r^2-2r\cos t)$. Its extreme values are $(1+r)/(1-r)$ and its reciprocal since $\beta$ is onto. Taking logarithms proves the strength and distance formulas, including repeated poles.

**Reconstruction and range.** If all observed ratios are constant, all poles must coincide. Conversely choose any common pole $z$, any boundary homeomorphism $\beta$ and any $a_1>0$; set $G=H_1/(a_1P(z,\beta))$ and use the constant channel ratios for the relative strengths. This is the whole family in that case, also for a single channel.

Otherwise choose a nonconstant ratio and label its channels $1,2$. Use the isometry and scale to put $a_1=1$, $z_1=0$, $z_2=r>0$, and choose reflection if necessary so $\beta$ has positive orientation relative to the selected orientation of the sensor circle. The first reading now gives $G=H_1$. Obtain $a_j$ from the midpoint for $(1,j)$ and set $p_j=H_j/(a_j H_1)$. The radius $r$ is determined by the half-range for $(1,2)$. Write $\beta=e^{it}$ locally. The normalized pair gives the scalar function

$$ U(s)=\frac{1+r^2-(1-r^2)/p_2(s)}{2r}=\cos t(s).$$

Require $U$ to have range $[-1,1]$ with a unique maximum and minimum. On the positively oriented arc from the maximum to the minimum it must decrease strictly, and on the other arc increase strictly. These conditions give the unique increasing registration: take $t=\arccos U$ on the first arc and $t=2\pi-\arccos U$ on the second. Its endpoint values glue continuously on the circle. Without the orientation convention the other answer is its complex conjugate.

Read the remaining reciprocal profiles in this recovered angle. A necessary and sufficient test on each is

$$p_j(\beta^{-1}(e^{it}))^{-1}=A_j-B_j\cos t-C_j\sin t,\qquad A_j\ge1,\quad A_j^2-B_j^2-C_j^2=1.$$

Indeed $A_j=(1+|z_j|^2)/(1-|z_j|^2)$ and $B_j+iC_j=2z_j/(1-|z_j|^2)$, which uniquely invert to $z_j=(B_j+iC_j)/(A_j+1)$. The coefficients are unique by linear independence on the full circle. This checks the whole curves, not merely their extrema. Positive continuous input passing these tests has the constructed realization by substitution. Since each normalization step removed only the stated isometry and strength scale and the normalized answer is unique, this proves the full ambiguity classification.

**Conditioning of the angular registration.** Compare two realized data sets on the same sensor circle with $\max_j\|\log H_j-\log\widetilde H_j\|_\infty\le\epsilon$, using the same pair for the normalization. Fix constants $0<r_0\le r\le r_1<1$ for both normalized second poles. Log-ratios differ by at most $2\epsilon$, hence so do their extrema, midpoints and half-ranges. This bounds differences of log strength ratios and distances. The radius formula is Lipschitz, and both normalized $p_2$ stay between positive finite bounds. The formula for $U$ therefore gives $\|U-\widetilde U\|_\infty\le C\epsilon$.

For clarity, the change from cosine to an oriented circle map does not require the locations of extrema in sensor coordinates to be stable. Compare the increasing map $h=\widetilde\beta\circ\beta^{-1}$ with the identity in angular coordinates; then $|\cos h(t)-\cos t|\le\eta=C\epsilon$. For $x,y\in[0,\pi]$ one has $|x-y|\le C_1|\cos x-\cos y|^{1/2}$: the cosine difference is $2\sin((x+y)/2)\sin(|x-y|/2)\ge2\sin^2(|x-y|/2)$. For small $\eta$, choose the increasing degree-one lift with $h(0)$ within $C_1\sqrt\eta$ of zero. Its value at $\pi$ is within $C_1\sqrt\eta$ of $\pi$, since it is between $h(0)$ and $h(0)+2\pi$ and has cosine near $-1$. Throughout $[0,\pi]$, monotonicity now keeps $h(t)$ in that interval enlarged by $C_1\sqrt\eta$ on both ends. Reflect any slight overshoot at the corresponding endpoint back into the interval (unchanged cosine and a move of at most $2C_1\sqrt\eta$); the cosine inequality then bounds $|h(t)-t|$ by $3C_1\sqrt\eta$. The other semicircle follows by the same argument using $h(2\pi)=h(0)+2\pi$. This proves the uniform angular bound. Sharpness: fix $z_1=0$, $z_2=r\in(0,1)$, both strengths and gain equal to one. Compare identity registration with an increasing piecewise linear registration fixing the complement of $[0,2u]$ and sending $u$ to $3u/2$. Angular error is $u/2$, but the log of the second kernel has angular derivative $O(u)$ in that interval and the first kernel is constant. The log-profile error is $O(u^2)$.

**A transverse third pole.** Assume in addition in both normalized configurations $|z_3|\le r_2<1$, $|\operatorname{Im}z_3|\ge b_0>0$. Constants below depend on these bounds and the anchor bounds just stated. Once again write $A_j,B_j,C_j$ for the reciprocal-profile coordinates. Direct substitution gives

$$\cosh d(z_i,z_j)=A_i A_j-B_i B_j-C_i C_j.$$

For instance use $\cosh(2\operatorname{artanh}u)=(1+u^2)/(1-u^2)$ in the disk distance formula and expand. As $z_1=0$, $C_2=0$, $B_2=2r/(1-r^2)>0$, the distances give $A_3=\cosh d(z_1,z_3)$, $B_3=(A_2A_3-\cosh d(z_2,z_3))/B_2$ and $|C_3|=\sqrt{A_3^2-1-B_3^2}$. These quantities differ from their tilded versions by $O(\epsilon)$: the distances are bounded above, and both $B_2$ and $|C_3|$ are bounded away from zero. The remaining sign is stable in the oriented normalization. At a label where $\beta=i$, the preceding square-root bound puts $\widetilde\beta$ within $O(\sqrt\epsilon)$ of $i$. Comparing the reciprocal third readings there gives $C_3-\widetilde C_3=O(\sqrt\epsilon)$, since the normalized third readings are bounded above and below and the coefficients are bounded. For small enough error the signs therefore agree, upgrading the difference of the signed coefficients to $O(\epsilon)$ by the magnitude estimate. Finally the second reading gives $\cos t$ to $O(\epsilon)$, while the third gives $\sin t=(A_3-B_3\cos t-1/p_3)/C_3$ to $O(\epsilon)$ uniformly. Chord distance and shorter angular distance on the unit circle are comparable, proving the Lipschitz registration estimate. This uses noncollinearity quantitatively; it does not give a uniform Lipschitz inverse as the third pole approaches the anchoring diameter.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson kernel and its integral formula. The multiplicative observation model is a hypothesis; the calibration, range, isometry ambiguity and stability bounds are deductions here.
