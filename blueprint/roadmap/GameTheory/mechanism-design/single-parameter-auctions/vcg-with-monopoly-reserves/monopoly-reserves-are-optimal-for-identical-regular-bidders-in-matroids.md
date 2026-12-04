# Monopoly reserves are optimal for identical regular bidders in matroids

In a matroid environment with valuations drawn i.i.d. from a regular distribution with a strictly increasing virtual valuation, the winners of VCG with the common monopoly reserve maximize the virtual surplus at every profile with distinct values, so this mechanism is revenue-optimal among truthful, individually rational mechanisms.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)
- [VCG with monopoly reserves 2-approximates the optimal revenue in matroid environments](vcg-with-monopoly-reserves-2-approximates-the-optimal-revenue-in-matroid-environments.md)

## Proof depends on

- [The greedy algorithm finds maximum-weight independent sets for real weights](../../../../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/the-greedy-algorithm-finds-maximum-weight-independent-sets-for-real-weights.md)

## Expansion

Among the bidders meeting the reserve, values and virtual values are ordered the same way, and a maximum-weight independent set of a matroid with nonnegative weights depends only on the order of the weights (it is produced by the greedy algorithm). A good expansion uses the [greedy algorithm for real weights](../../../../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/the-greedy-algorithm-finds-maximum-weight-independent-sets-for-real-weights.md), whose output depends only on the order of the weights, and the case of nonnegative real weights, the case here since the virtual values of the bidders meeting the reserve are nonnegative, follows from it, since a rational approximation can keep the order of the weights and a strict inequality between two sums, and scaling then gives natural-number weights), and derives optimality from the upper bound in the matroid commensurability result.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.2, Remark 3.12 (citing Dughmi, Roughgarden and Sundararajan).
