# Sum split word

For lists of 16-bit words, a sum can be split between octets `j` and `k` of the same word. Put `[j, 0]` in
the first group and `[0, k]` in the second to preserve byte positions (RFC 1071 §2(A), example 3).
