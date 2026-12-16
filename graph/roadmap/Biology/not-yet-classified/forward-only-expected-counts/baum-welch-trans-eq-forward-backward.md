# Baum Welch Trans eq forward Backward

For a finite state type with decidable equality, a start/end HMM with transition weights $T$
and emission weights $E$ in a semifield, a finite indexed family of letter sequences $X_u$
(letters $x_{u,t}$ = `seq u t`, length $L_u$ = `len u`, total weight $P(X_u)$, forward values
$f_u(k, i)$ and backward weights $b_u = b_{L_u}$) and states $i, j$, the Baum–Welch transition
update is

$$T^{\mathrm{new}}_{i,j} = \frac{\sum_u m_u(j)/P(X_u)}{\sum_v \sum_u m_u(v)/P(X_u)},$$

where

$$m_u(v) = \sum_{k=0}^{L_u-1} f_u(k, i)\, T_{i,v}\, E_v(x_{u,k+1})\, b_u(k+1, v)
  + [v = \mathrm{End}]\, f_u(L_u, i)\, T_{i,\mathrm{End}}.$$

Division by zero gives $0$, the semifield's totalized division.

## Sources

- I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (1). There the sum runs over $k = 1, \dots, L$; the boundary terms here (the transitions out of Start and the last transition into End) are derived here from their Theorem 1.
