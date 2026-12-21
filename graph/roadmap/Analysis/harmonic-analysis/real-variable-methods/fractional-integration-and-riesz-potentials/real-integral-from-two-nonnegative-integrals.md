# Real integral from the two nonnegative parts

Let $\mu$ be a measure on a measurable space $X$ and let $h:X\to\mathbb R$ be integrable. Put $h_+(x)=\max(h(x),0)$ and $h_-(x)=\max(-h(x),0)$, viewed in $[0,+\infty]$. The Bochner integral satisfies

$$
\int_X h\,d\mu=\operatorname{toReal}\left(\int_X h_+\,d\mu\right)-\operatorname{toReal}\left(\int_X h_-\,d\mu\right).
$$

Here $\operatorname{toReal}$ keeps finite values and maps infinity to zero.

## Sources

- Mathlib, [`MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L486-L488).
