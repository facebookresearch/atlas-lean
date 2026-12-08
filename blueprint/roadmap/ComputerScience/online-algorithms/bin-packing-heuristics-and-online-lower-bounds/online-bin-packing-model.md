# Deterministic online bin packing algorithms

A **deterministic online bin-packing algorithm** with capacity `$C$` is a rule that, given the items seen so far and the current bins, chooses for the next item an existing bin with room or a new bin, never moving items afterwards. Item sizes and capacity are natural numbers, including zero, and every arriving item must fit individually. Bins are ordered by creation and items within each bin by arrival; no empty bins are opened. Equivalently, its packing of a prefix is a function of that prefix, starting with no bins, packing every individually fitting prefix feasibly, and appending each individually fitting arrival to one existing bin with room or to one new singleton bin. Two structural facts hold for every such rule, whenever every item of `$\ell_1 \ell_2$` fits individually: the packing of `$\ell_1 \ell_2$` extends the packing of `$\ell_1$` bin by bin, with earlier bins prefix-extended and further bins appended, and if every item of `$\ell_2$` fails a predicate, the number of bins holding an item satisfying it is the same for both packings. First Fit is an online algorithm; it chooses the first bin with room in creation order and opens a new bin only when none fits. The **asymptotic competitive ratio** is `$\limsup_{n \to \infty} \sup_{\mathrm{OPT}=n} (\text{bins used}/n)$`, where `$n$` ranges over natural numbers and the supremum ranges over individually fitting finite input lists whose optimal bin count is `$n$`. The ratio takes values in the extended nonnegative reals, an empty supremum is zero, and division by zero gives zero for a zero numerator and infinity for a positive numerator.

## Expansion

Statement prerequisites:

- [Packings and the volume bound](packings-and-volume-bound.md)

## Sources

- A. C.-C. Yao, "New Algorithms for Bin Packing", Journal of the ACM 27(2), 1980.
- J. Balogh, J. Békési, G. Dósa, L. Epstein and A. Levin, "A New and Improved Algorithm for Online Bin Packing", 26th European Symposium on Algorithms (ESA), 2018.
