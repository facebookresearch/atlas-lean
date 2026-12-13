# Heapify succ cons

For `heapify (n+1) (x :: xs)`, let `(l, ys) = heapify ((n+1)/2) xs`
   and `(r, zs) = heapify (n/2) ys`. The result is `(siftDown l x r, zs)`.
