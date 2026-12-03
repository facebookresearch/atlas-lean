# The Pigouvian tax when welfare weights are equal

Under the hypotheses of [the modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md), suppose that the social marginal values of
income are equal across individuals, $\lambda^*_n = \eta$ for almost every $n$, and that the matrix

$$\begin{pmatrix} \bar\varepsilon_{lt} & \overline{\gamma\varepsilon_{qt}} \\ \bar\varepsilon_{l\tau} & \overline{\gamma\varepsilon_{q\tau}} \end{pmatrix}$$

is invertible. Then the income tax is zero, $t = 0$; the corrective tax is the Pigouvian rate, $\tau = \alpha\mu/\bar\lambda^* = \alpha\mu/\eta$; the marginal cost of public
funds is $1$; and environmental quality satisfies the Samuelson rule

$$N \int \frac{u_E}{u_c}\,dF = \frac{\mu}{\eta}.$$

Proof: with $\lambda^*_n = \eta$ a.e., $\bar\lambda^* = \eta$, so $\mathrm{MCF} = 1$, and every covariance with $\lambda^*_n$ vanishes, so $\xi_l = \xi_q = \xi_E = 0$. Write
$X = t/(1 - t)$ and $Y = (\tau - \alpha\mu/\bar\lambda^*)/(1 + \tau)$. The income tax and pollution tax rules of the main page become
$0 = -X\bar\varepsilon_{lt} - Y\,\overline{\gamma\varepsilon_{qt}}$ and

$$0 = -\big(X\bar\varepsilon_{l\tau} + Y\,\overline{\gamma\varepsilon_{q\tau}}\big)/\bar\gamma,$$

a homogeneous linear system in $(X, Y)$ with the invertible matrix
above, so $X = Y = 0$, that is $t = 0$ and $\tau = \alpha\mu/\bar\lambda^*$. The environmental-quality rule, with $\xi_E = 0$ and $X = Y = 0$, reads $N \int u_E/u_c\,dF = \mu/\eta$.

## Depends on

- [The modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md)

## Proof depends on

- [The modified Pigouvian tax at the second-best optimum](the-modified-pigouvian-tax-at-the-second-best-optimum.md)

## Sources

- Bas Jacobs and Ruud A. de Mooij, "Pigou meets Mirrlees: On the irrelevance of tax distortions for the second-best Pigouvian tax", *Journal of Environmental Economics and Management* 71 (2015), 90–108, <https://doi.org/10.1016/j.jeem.2015.01.003>, section "Optimal linear taxation", Proposition 1 (first-best optimum), equations (19)–(20), and its proof ("set all social
  welfare weights equal to $\eta$"). The page states the result conditional on equal social marginal values of income; the source's
  motivation through individualized lump-sum taxes is not modelled here. The invertibility of the elasticity matrix, which the proof
  needs to conclude $t = 0$ and $\tau = \alpha\mu/\bar\lambda^*$, is stated as a hypothesis.
