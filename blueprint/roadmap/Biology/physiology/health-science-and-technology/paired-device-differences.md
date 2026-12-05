# A difference-versus-mean plot for two clinical devices

A pair of devices can track the same changes while disagreeing about their size. A difference-versus-mean plot preserves the sign and units of the disagreement and shows whether it changes over the observed measurement range.

Take one paired reading $(a_i,b_i)$ of the same quantity on each subject $i$, expressed in the same units. Fix the orientation as device A minus device B.

**Definition.** The difference-versus-mean plot contains one point for each subject:

$$
(m_i,d_i)=\left(\frac{a_i+b_i}{2},\ a_i-b_i\right).
$$

Both axes retain the units of the readings. The horizontal zero-difference line marks equal readings; a vertical displacement describes a discrepancy, not an error relative to a known truth. Swapping device labels preserves $m_i$ and negates $d_i$. With first Wright and first mini-Wright peak flow readings of 494 and 512 L/min, the point is (503, −18) L/min. An approximately horizontal band supports using a single additive summary; a trend or a widening band calls that choice into question.

## Depends on

None.

## Proof depends on

None; the plotted coordinates are defined directly.

## Sources

- J. M. Bland and D. G. Altman, [Statistical methods for assessing agreement between two methods of clinical measurement](https://www-users.york.ac.uk/~mb55/meas/ba.pdf), *The Lancet* (1986), Table 1 and “Measuring agreement,” Figure 2.
