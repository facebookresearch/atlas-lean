# Maximin rent division

Housemates who value rooms in money, with each person's values summing to the rent, are assigned rooms and prices summing to the rent; among the envy-free solutions, a maximin solution maximizes the smallest utility of any housemate.

## Idea

Envy-freeness alone can allow visibly unfair outcomes: with three rooms, rent $3$ and each housemate valuing their own room at $3$ and the others at $0$, giving everyone their own room and charging one person $3$ and the others $0$ is envy-free, since the charged person has utility $0$ and would also get $0$ from either free room. Gal, Mash, Procaccia and Zick propose choosing, subject to envy-freeness, a solution that optimizes a social-justice criterion, and single out the maximin solution. Their existence and computability results are proved in the journal version and are not stated here.

## Statements

- [Rent division and maximin solutions](rent-division-and-maximin-solutions.md)

## Sources

- Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, "Which Is the Fairest (Rent Division) of Them All?", *Proceedings of the 26th International Joint Conference on Artificial Intelligence* (IJCAI 2017), <https://www.ijcai.org/proceedings/2017/0678.pdf>, extended abstract of the paper of the same title in *Journal of the ACM* (2017), <https://doi.org/10.1145/3131361>; only the IJCAI extended abstract was read.
