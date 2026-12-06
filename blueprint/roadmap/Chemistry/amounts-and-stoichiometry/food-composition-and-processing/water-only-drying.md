# When removing water increases the solids fraction

A dryer can concentrate solids without making any. Compare the mass of solids per kilogram of product before and after the step; the mass of solids itself belongs in a separate account.

**Theorem (water-only removal).** Let $S,W\ge 0$ be the initial dry-solids and water masses in the batch. Suppose the only material to cross its boundary is $E$ units of water leaving, where $0\le E\le W$; neither component is produced or consumed. The final component masses are $S$ and $W-E$. Assume the retained mass $S+W-E$ is positive, so the initial mass $S+W$ is positive too. The final wet-basis solids fraction exceeds its initial value **if and only if** $S>0$ and $E>0$.

## Why both conditions matter

Subtract the two mass fractions on their common denominator:

$$
\frac{S}{S+W-E}-\frac{S}{S+W}=\frac{SE}{(S+W-E)(S+W)}.
$$

The denominator is positive. The numerator is nonnegative and is positive exactly when both factors are positive. With no water removed the fraction is unchanged. Starting with 10 kg of pure water and removing 4 kg gives $0/10=0/6=0$, despite positive removal. Removing all 10 kg instead leaves no product: the final fraction is undefined, not zero. If $S>0$ and all the water is removed, the final solids fraction is one; this is a strict rise exactly when water was present initially.

This is a component balance, not a rate law. It gives no drying time. If solids leave as dust or non-water volatiles, put that loss in the solids account before comparing fractions.

## Depends on

- [Wet-basis moisture content](../moisture-content-on-wet-and-dry-bases/wet-basis.md) (the solids fraction is its complement for positive total mass).
- [Finite-window material balance](../process-material-balances/finite-window-work-in-process-balance.md) (applied separately to solids and water).

## Proof depends on

- [Wet-basis moisture content](../moisture-content-on-wet-and-dry-bases/wet-basis.md)
- [Finite-window material balance](../process-material-balances/finite-window-work-in-process-balance.md)

## Sources

- D. Seth, [Introduction to Material and Energy Balance](https://ebooks.inflibnet.ac.in/ftp02/chapter/introduction-to-material-and-energy-balance/), §§3.2 and 3.4–3.5.2: evaporated water and retained product close the total balance; dry solids are the unchanged component. §3.6, Problem 1 applies this balance to milk solids.
- OpenStax, [Elementary Algebra 2e, §2.7](https://openstax.org/books/elementary-algebra-2e/pages/2-7-solve-linear-inequalities), “Solve Inequalities using the Division and Multiplication Properties of Inequality.” The strict comparison above is the positive-denominator comparison applied to the component balance, not an empirical claim about every dryer.
- FAO, [Grain Storage Techniques, chapter 5](https://www.fao.org/4/t1838e/t1838e0u.htm), “Drying Mechanisms,” especially Figure 5.1 and the discussion of empirical drying curves.
