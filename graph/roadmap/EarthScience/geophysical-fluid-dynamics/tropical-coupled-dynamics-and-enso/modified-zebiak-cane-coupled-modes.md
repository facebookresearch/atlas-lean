# Unstable coupled modes in Xie and Jin's Zebiak–Cane model

Xie and Jin diagnose instability at a fixed mean state, without an annual cycle. Their model couples a Gill-type atmosphere to a reduced-gravity ocean and a surface mixed layer. Surface temperature anomalies affect the wind stress, which in turn drives the ocean.

Let $H$ be the uniform part of the upper-layer depth, $S$ the wind stress intensity as a percentage of the reference climatology, and $P$ the fixed model parameters. The study uses depths from $130$ to $160$ metres in steps of one metre and intensities from $80$ to $120$ percent in steps of one percentage point. For the corresponding mean state $\bar X(H,S)$, take as input the real Jacobian $L=L[\bar X(H,S),P]$ of the coupled tendencies. At the authors' resolution the linear system is

$$
\dot X=LX,\qquad X=(q,T)\in\mathbb R^{899}\times\mathbb R^{540},
$$

where $q$ contains the ocean wave amplitudes. The model recovers currents and thermocline displacement from $q$. The atmosphere diagnoses wind stress from $T$, the block of sea surface temperature anomalies.

An **unstable coupled mode** of this linearization is a pair $(\lambda,v)$ with $\lambda\in\mathbb C$ and $v\in\mathbb C^{899}\times\mathbb C^{540}$ satisfying

$$
v\ne0,\qquad Lv=\lambda v,\qquad \operatorname{Re}\lambda>0.
$$

The growth rate used to rank the modes is $\operatorname{Re}\lambda$; the temperature block of $v$ gives the spatial pattern of the surface temperature anomaly.

## Depends on

- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. With entrainment efficiency $0.5$, Xie and Jin computed growth for mode I and decay for mode II at $H=150$ metres and $S=100$ percent. At $145$ metres and $105$ percent both grew (§3a, p. 1947; Fig. 2b,d, p. 1948). In the five cases plotted in §3b they located the temperature centres of modes I and II in Niño-3 and Niño-4, respectively, and labelled mode I eastern Pacific and mode II central Pacific (§3b, p. 1948; Figs. 3–4, p. 1949).

## Sources

- R. Xie and F.-F. Jin, [*Two Leading ENSO Modes and El Niño Types in the Zebiak–Cane Model*](https://www.osti.gov/servlets/purl/1541844), *Journal of Climate* 31 (1 March 2018), §§2a–2b, pp. 1944–1946, and §3, Eq. (2) and the paragraphs following it, pp. 1946–1947.
