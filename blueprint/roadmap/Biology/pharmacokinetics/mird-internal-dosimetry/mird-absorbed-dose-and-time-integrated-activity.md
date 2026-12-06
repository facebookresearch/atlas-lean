# MIRD absorbed dose and time-integrated activity

For a radiopharmaceutical with activity $A(r_S, t)$ in each of finitely many source regions $r_S$ at time $t$ after administration, the MIRD formalism writes the mean absorbed dose to a target region $r_T$ as

$$D(r_T) \;=\; \sum_{S} \tilde A(r_S)\, S(r_T \leftarrow r_S), \qquad \tilde A(r_S) \;=\; \int_0^\infty A(r_S, t)\, dt,$$

where $\tilde A(r_S)$, the time-integrated activity, is taken to be $0$ when $A(r_S, \cdot)$ is not integrable on $(0, \infty)$, and

$$S(r_T \leftarrow r_S) \;=\; \frac{\Delta\, \phi(r_T \leftarrow r_S)}{M(r_T)}$$

is the S value: $\Delta$ is the mean energy emitted per decay, $\phi(r_T \leftarrow r_S) \in [0,1]$ the fraction of energy emitted in $r_S$ that is absorbed in $r_T$, and $M(r_T)$ the target mass; with the convention $x/0 = 0$, $S(r_T \leftarrow r_S) = 0$ when $M(r_T) = 0$.

## Remarks

**The source's version.** Sgouros, Bodei, McDevitt and Nedrow describe the absorbed dose as "the energy absorbed per unit mass of tissue" ("Dosimetry") and give "the fundamental definition (Eq. 1) of absorbed dose, $D$, given by the differential of the average energy imparted to matter ($\bar\varepsilon$) divided by the mass ($m$) that has absorbed $\bar\varepsilon$", $D = d\bar\varepsilon/dm$ (Box 1, Eq. 1); they give the MIRD reformulation $D(r_T \leftarrow r_S) = \tilde A(r_S)\, S(r_T \leftarrow r_S)$ (Eq. 2), the time-integrated activity $\tilde A(r_S) = \int_0^\infty A(r_S, t)\, dt$, "the total number of disintegrations" (Eq. 3), the S value, which "incorporates quantities reflecting the total emitted energy per radionuclide disintegration, Δ, the fraction of the energy emitted from a source region ($r_S$) that is absorbed in a target region ($r_T$), $\phi(r_T \leftarrow r_S)$, and the mass of the target", and, for tissues that "rapidly accumulate some fraction of the administered activity and then clear it over time", an exponential activity curve: "$A(r_S, t)$ can be equated to an exponential function representing clearance of the radioactivity from a particular source tissue with a clearance rate that is the sum of the biological clearance rate ($\lambda_B$) and the physical decay rate ($\lambda_P$). $\lambda_B + \lambda_P = \lambda_e$, the effective (e) clearance rate; $A_0$ and $f_S$ are the administered activity and fraction in the source tissue (s), respectively, at t = 0" (Box 1 and its figure), which the page writes as $A(r_S, t) = f_S A_0\, e^{-\lambda_e t}$. Box 2 obtains the dose to a target element as the sum over all source volume elements; the page takes $D(r_T)$ as the sum of Eq. 2 over source regions. Their version is stated for activities integrable over $(0, \infty)$, so that $\tilde A(r_S)$, "the total number of disintegrations", is finite, and for a positive target mass, both of which they leave implicit.

See also [the time-integrated activity](time-integrated-activity.md), which defines $\tilde A$ as the integral of the activity over $(0, \infty)$, $0$ when the activity is not integrable there, and [the S value](s-value.md), which defines $S(r_T \leftarrow r_S) = \Delta\, \phi(r_T \leftarrow r_S)/M(r_T)$, $0$ when the target mass is $0$.

## Expansion

The dose to $r_T$ from decays in $r_S$ is the number of decays times the energy each deposits in $r_T$, divided by the mass of $r_T$. That is $\tilde A\,\Delta\,\phi/M$, and contributions from different sources add. For $\lambda_e > 0$, the integral of $f_SA_0e^{-\lambda_et}$ over $[0,\infty)$ is $f_SA_0/\lambda_e$; since $\lambda = \log 2/T$ for each process with positive rate, $\lambda_e = \lambda_B + \lambda_P$ gives the harmonic relation for $T_e$. The factorization separates patient pharmacokinetics, measured by serial quantitative imaging to fit time–activity curves, from radionuclide physics and anatomy, which are tabulated for reference phantoms. For therapy, where tumour doses and patient-specific anatomy matter, voxel-level dosimetry replaces region-level S values with Monte Carlo or point-kernel calculations on PET/CT or SPECT/CT activity maps. Dose rate matters as well as total dose: the same $30$ Gy delivered over weeks at an exponentially decreasing rate has a very different effect from the same dose given in daily $2$-Gy radiotherapy fractions.

The following is derived here, not stated in the source. On the source's setting, activities integrable over $(0, \infty)$ and positive target masses, neither convention of the statement applies, and $D(r_T)$, $\tilde A(r_S)$ and $S(r_T \leftarrow r_S)$ are the source's. Under mono-exponential clearance with rates $\lambda_B > 0$ and $\lambda_P > 0$, so that $\lambda_e = \lambda_B + \lambda_P > 0$,

$$\tilde A(r_S) = \frac{f_S A_0}{\lambda_e} = \frac{f_S A_0\, T_e}{\log 2}, \qquad \frac{1}{T_e} = \frac{1}{T_B} + \frac{1}{T_P},$$

with $T = \log 2/\lambda$ the half-life at each rate, so the effective half-life $T_e$ is shorter than both the biological half-life $T_B$ and the physical half-life $T_P$.

## Sources

- G. Sgouros, L. Bodei, M. R. McDevitt, J. R. Nedrow, "Radiopharmaceutical therapy in cancer: clinical advances and challenges", *Nature Reviews Drug Discovery* 19(9) (2020) 589–608, Box 1 (Equations 1–3 and its figure) and Box 2, and sections "Dosimetry" and "Mechanism and biological effects", <https://doi.org/10.1038/s41573-020-0073-9> (PMC7390460).
