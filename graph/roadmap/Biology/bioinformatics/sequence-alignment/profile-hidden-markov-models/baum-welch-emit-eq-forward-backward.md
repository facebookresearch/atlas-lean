# Baum Welch Emit eq forward Backward

For finite state and letter types with decidable equality, a start/end HMM over a semifield, a
finite indexed family of letter sequences $X_u$ (letters $x_{u,t}$ = `seq u t`, length
$L_u$ = `len u`, total weight $P(X_u)$, forward values $f_u(t, i)$ and backward weights
$b_u = b_{L_u}$), a state $i$ and a letter $y$, the Baum–Welch emission update is

$$E^{\mathrm{new}}_i(y) = \frac{\sum_u m_u(y)/P(X_u)}{\sum_a \sum_u m_u(a)/P(X_u)}, \qquad
  m_u(a) = \sum_{t=1}^{L_u} [x_{u,t} = a]\, f_u(t, i)\, b_u(t, i).$$

Division by zero gives $0$, the semifield's totalized division.

## Sources

- I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (2).
