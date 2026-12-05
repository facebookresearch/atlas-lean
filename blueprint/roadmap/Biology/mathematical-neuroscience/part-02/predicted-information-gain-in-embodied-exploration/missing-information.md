# Missing Information

Missing information in bits, summed without weights over all action–state rows.
By `crossEntropy_eq_shannonEntropy_add_klDiv`, each summand is the row's
Kullback–Leibler divergence divided by `Real.log 2`. Shannon entropy is finite, so
subtracting it preserves an infinite penalty for a support mismatch.
