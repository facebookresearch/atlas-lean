# Same first observation, same path probabilities, over two rounds

For any number `k` of
arms and two two-round reward tables `x` and `y` that give arm `j` the same first-round reward,
every policy gives every arm sequence that starts with arm `j` the same probability on both
tables: the second round's draw depends on the observed history, and that history is the same.
(The second-round rewards on the path may differ.)
