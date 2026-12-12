# Braun heapify

The heap built by `heapify` satisfies the Braun invariant, when
   `n ≤ xs.length`: `heapify n xs` takes the first `n` elements of
   `xs`. Without the premise the claim is false (e.g. `heapify 4
   [1, 2, 3]` builds a left-heavy tree).
