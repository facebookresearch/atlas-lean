# Upper tangent

Run the tangent loop on `Hl` and `Hr` from the last index of `Hl` and
index $0$ of `Hr`, with fuel `Hl.length + Hr.length + 1`. For upper hull chains `Hl` of a left
point set and `Hr` of a right one, these indices are the rightmost vertex of `Hl` and the leftmost
vertex of `Hr`. Returns the final indices and the number of orientation tests performed.
