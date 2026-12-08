# A VCG winner pays at least the value of a bidder it could be swapped for

In a [single-parameter environment](single-parameter-environments-and-vcg-with-reserves.md), let $W$ be the winners of $\mathrm{VCG}_r$ at the profile $v$, let $i \in W$, and let $j \notin W$ meet its reserve, $v_j \ge r_j$. If $W \setminus \{i\} \cup \{j\}$ is feasible, then the payment of $i$ is at least $v_j$.

## Proof sketch

By the [payment formula](vcg-with-reserves-is-truthful-with-threshold-payments.md), $p_i(v) \ge \max_{S} \sum_{S} v_k - \sum_{W \setminus \{i\}} v_k$ over feasible sets $S$ of bidders other than $i$ meeting their reserves. The set $W \setminus \{i\} \cup \{j\}$ is one of them, with surplus $\sum_{W \setminus \{i\}} v_k + v_j$.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [VCG with reserves is truthful with threshold payments](vcg-with-reserves-is-truthful-with-threshold-payments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.2, Proposition 3.6.
