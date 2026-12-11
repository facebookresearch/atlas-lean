# Count Run Traced first last gate regression

The post-scan first/last gate is reachable: `[1,3,2]` discovers length
two, rereads indices zero and one, takes the true endpoint branch, and performs
no write.
