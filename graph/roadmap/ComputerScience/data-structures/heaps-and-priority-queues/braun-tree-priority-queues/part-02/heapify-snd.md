# Heapify snd

`heapify` leaves `xs.drop n` unconsumed: `(heapify n xs).2 = xs.drop n`
   when `n ≤ xs.length`, proved by strong induction on `length xs`.
