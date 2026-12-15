# Height acomplete

The closed form for the height of an almost-complete tree:
   `height t = Nat.clog 2 (numNodes t + 1)`. For a non-empty tree this is
   `Basic`'s `acomplete_height_log` (`height t = Nat.log2 (numNodes t) + 1`)
   in ceiling-logarithm form, via the two-sided numNodes bounds
   (`numNodes_add_one_le_pow_height`, `acomplete_size_sharp`) and the
   `Nat.clog` characterisation lemmas; the empty tree is checked
   directly.
