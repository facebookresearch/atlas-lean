# Robust feasibility of an irrigation plan

On a horizon of $n$ steps let the soil water evolve as $S_{k+1} = S_k + I_k + w_k$ for $k < n$, where the irrigation
$I_k = r_k(S_k)$ is given by a rule $r$ from the step and the current storage, not from the current disturbance, and each
disturbance lies in a forecast interval $[w_{\mathrm{lo},k}, w_{\mathrm{hi},k}]$ with $w_{\mathrm{lo},k} \le w_{\mathrm{hi},k}$.
At storage $s$, the [action interval](action-interval.md) of step $k$ is

$$A_k(s) = \bigl[\max(0,\ S_{\min} - s - w_{\mathrm{lo},k}),\ \min(I_{\mathrm{cap}},\ S_{\max} - s - w_{\mathrm{hi},k})\bigr],$$

the depths $I$ with $0 \le I \le I_{\mathrm{cap}}$ and $S_{\min} - s - w_{\mathrm{lo},k} \le I \le S_{\max} - s - w_{\mathrm{hi},k}$.
If $A_k(s)$ is nonempty for every step $k$ and every $s \in [S_{\min}, S_{\max}]$, there is a rule $r$ with
$0 \le r_k(s) \le I_{\mathrm{cap}}$ for every step $k$ and every $s \in [S_{\min}, S_{\max}]$ such that, for every
$S_0 \in [S_{\min}, S_{\max}]$ and every disturbance sequence within the forecast intervals, the [storage](storage.md)
satisfies $S_t \in [S_{\min}, S_{\max}]$ for every $t \le n$.

## Sources

- R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56, 1998, Chapter 8, the soil water stress coefficient (Equations 80–81) and the root-zone water balance (Equations 85 and 88), <https://www.fao.org/3/x0490e/x0490e0e.htm>.
