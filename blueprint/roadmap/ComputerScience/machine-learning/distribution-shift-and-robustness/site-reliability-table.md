# Site reliability at an attained forecast value

A reliability table compares forecasts with event fractions among examples receiving the same score. A site-specific table and a pooled table condition on different populations.

**Definition.** Fix a finite table of encounters, each with a site $g_i$, a forecast $s_i\in[0,1]$ and an observed binary outcome $y_i$. For a site $g$ and score value $s$, put $n_{gs}=\#\{i:g_i=g,\ s_i=s\}$ and $k_{gs}=\sum_{i:g_i=g,\,s_i=s} y_i$. The empirical reliability profile at $g$ is the partial function

$$
r_g(s)=k_{gs}/n_{gs}\qquad(n_{gs}>0).
$$

Site calibration means $r_g(s)=s$ for every attained score at that site. Pooled calibration uses $r(s)=\sum_g k_{gs}/\sum_g n_{gs}$ wherever the total count is positive. Neither definition assumes independent draws. For a bin containing multiple distinct scores, compare its event fraction to its mean forecast; agreement of bin averages is weaker than agreement at every attained score.

## Worked check

At forecast $1/4$, let two sites record two and eight events in twenty encounters each. The pooled fraction is $10/40$, but neither $2/20$ nor $8/20$ equals $1/4$. If the second site contributes no encounters instead, its fraction is undefined, not an observed zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vaicenavicius et al., [“Evaluating model calibration in classification”](https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf), AISTATS (2019), §§3.1 and 4.4, “Classical reliability diagrams.” The finite table uses the uniform empirical law, restricted to the indicated site or pooled without restriction.
