# Take nths 0 cons

`take_nths 0 k (x :: xs) = x :: take_nths (2 ^ k - 1) k xs`.
