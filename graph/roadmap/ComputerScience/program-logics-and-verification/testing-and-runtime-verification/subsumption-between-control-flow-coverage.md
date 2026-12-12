# Branch coverage subsumes statement coverage

Fix a directed flow graph, whose nodes are the basic blocks and whose edges are the possible control transfers, and a set of [paths](path.md) of it, the paths that the test cases of a test suite follow. If every node of the graph is an endpoint of some edge, then every set of paths that satisfies [branch coverage](branch-coverage.md), where every edge occurs as a consecutive pair in some path, also satisfies [statement coverage](statement-coverage.md), where every node lies on some path. Hence branch coverage [subsumes](subsumes.md) statement coverage on flow graphs in which every node is an endpoint of an edge, in particular on connected flow graphs with at least two nodes.

## Remarks

Statement coverage does not subsume branch coverage, and [multiple condition coverage](multiple-condition-coverage.md) subsumes [condition coverage](condition-coverage.md), where the conditions are observed through [evaluations](evaluations.md); these two statements have their own declarations in the same module.

The source's claims beyond the statement above. On the two statement-level criteria: "Notice that statement coverage is so weak that even some control transfers may be missed from an adequate test." and "Branch coverage is stronger than statement coverage because if all edges in a flow graph are covered, all nodes are necessarily covered. Therefore, a test set that satisfies the branch coverage criterion must also satisfy statement coverage." (Zhu, Hall and May, Section 2.1.1, p. 374.) On infeasible elements: "It should be noted that none of the adequacy criteria discussed in this section are applicable due to the possible existence of infeasible elements in a program, such as infeasible statements, infeasible branches, infeasible combinations of conditions, and the like. These criteria, except path coverage, can be redefined to obtain finite applicability by only requiring the coverage of feasible elements." (Zhu, Hall and May, Section 2.1.1, p. 375.)

## Sources

- H. Zhu, P. A. V. Hall and J. H. R. May, "Software unit test coverage and adequacy", *ACM Computing Surveys* 29(4):366–427, 1997: Definitions 2.1, 2.2 and 2.5, the condition-coverage definition in Section 2.1.1, the discussion of infeasible elements, and Definition 5.1 (subsume relation).
