# Score

The score of a code: for each row, the similarity of its two incoming labels when at least
one exists, plus one `penalty` when the row contains at least one joined block. A projected root
contributes no incoming arc, and a two-arc block contributes the product of its arcs in
parent-to-child order.
